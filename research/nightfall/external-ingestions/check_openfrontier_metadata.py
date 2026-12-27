"""Metadata and content-hash audit; never prints prompts, model reasoning, solutions or raw completions."""
import collections as C,hashlib,json,pathlib,sys
import pyarrow.parquet as pq
P=pathlib.Path(sys.argv[1]) if len(sys.argv)>1 else pathlib.Path(__file__).resolve().parent
def counts(a):return dict(sorted(C.Counter(map(str,a)).items()))
def read(name,cols):
 p=P/(name+'.parquet');pf=pq.ParquetFile(p)
 table=pf.read(columns=cols)
 return {k:table[k].to_pylist() for k in cols}, {'rows':pf.metadata.num_rows,'row_groups':pf.metadata.num_row_groups,'bytes':p.stat().st_size,'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'schema_fields':pf.schema_arrow.names}
d,meta=read('default',['id','domain','source','model','difficulty','output_tokens','verified'])
out={'default':meta|{'unique_ids':len(set(d['id'])),'domain':counts(d['domain']),'model':counts(d['model']),'difficulty':counts(d['difficulty']),'distinct_sources':len(set(d['source'])),'verified':counts(d['verified']),'sum_output_tokens':sum(d['output_tokens'])}}
p,m=read('preferences',['id','domain','source','chosen_model','rejected_model','rejected_reason','is_infra_error']);c,mc=read('preferences_clean',['id','domain','source','chosen_model','rejected_model','rejected_reason'])
out['preferences']=m|{'infra_error':counts(p['is_infra_error']),'unique_ids':len(set(p['id']))}
out['preferences_clean']=mc|{'unique_ids':len(set(c['id'])),'is_exact_noninfra_id_set':set(c['id'])=={i for i,b in zip(p['id'],p['is_infra_error']) if not b},'reason_prefix_counts':counts([x.split(':')[0] for x in c['rejected_reason']])}
# Clean split was reindexed: compare exact row content excluding ID and the flag.
# Raw prompt/chosen/rejected strings are only hashed in memory and never output.
fields=['prompt','chosen','rejected','domain','source','chosen_model','rejected_model','rejected_reason']
pa=pq.read_table(P/'preferences.parquet',columns=fields+['is_infra_error']).to_pylist()
cb=pq.read_table(P/'preferences_clean.parquet',columns=fields).to_pylist()
def digest(row):
    return hashlib.sha256(json.dumps([row[k] for k in fields],ensure_ascii=False,separators=(',',':')).encode()).hexdigest()
x=C.Counter(digest(row) for row in pa if not row['is_infra_error'])
y=C.Counter(digest(row) for row in cb)
out['preferences_clean']['exact_noninfra_content_multiset_match_ignoring_ids']=x==y
out['preferences_clean']['content_matches_ignoring_ids']=sum((x&y).values())
r,mr=read('rollouts',['id','group_id','passed','reward','model','domain','output_tokens']);g=C.Counter(r['group_id'])
out['rollouts']=mr|{'unique_ids':len(set(r['id'])),'groups':len(g),'group_sizes':counts(g.values()),'reward':counts(r['reward']),'passed':counts(r['passed']),'pass_reward_mismatch':sum(bool(a)!=(b==1) for a,b in zip(r['passed'],r['reward']))}
out['total_physical_rows']=sum(out[k]['rows'] for k in ('default','preferences','preferences_clean','rollouts'))
out['scope']='Metadata recount and non-infrastructure preference content hash comparison of pinned parquet files, not verification of task answers, reasoning provenance, source rights or decontamination.'
print(json.dumps(out,indent=2,ensure_ascii=False))
