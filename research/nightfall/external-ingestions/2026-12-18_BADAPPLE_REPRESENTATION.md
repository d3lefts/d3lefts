# One apparent glyph, many underlying symbols — external ingestion v1

Date: 2026-12-18 (US Central). Source credit: [Kevin Lin / kevinlinxc](https://github.com/kevinlinxc), [Bad Apple in an emoji](https://github.com/kevinlinxc/badapple-in-an-emoji/tree/ce3bfd54d2a029d079b31ea0d68ad722300fddeb). The source README credits [Paul Butler's emoji demonstration](https://emoji.paulbutler.org/) as inspiration; that earlier demonstration was not independently inspected. This is external engineering, not a NIGHTFALL invention or a formal mathematical result.

## Source custody and evidence

| Object | Pinned source | Git blob |
| --- | --- | --- |
| Description | [README](https://github.com/kevinlinxc/badapple-in-an-emoji/blob/ce3bfd54d2a029d079b31ea0d68ad722300fddeb/README.md) | dbdb3c956cc6b9f89f7806acaccdb4d1a991aa18 |
| Builder | [build.py](https://github.com/kevinlinxc/badapple-in-an-emoji/blob/ce3bfd54d2a029d079b31ea0d68ad722300fddeb/build.py) | 9621d9ab991eb80cfc03b92fda6b74a491084265 |
| Generated demonstration | [badapple.py](https://github.com/kevinlinxc/badapple-in-an-emoji/blob/ce3bfd54d2a029d079b31ea0d68ad722300fddeb/badapple.py) | ce8de900f74326cba178ffd33714702d3fab20c3 |

The pinned root listing contains only these three files and no visible license file. GitHub reports the generated file as 4,899,147 bytes. Read the builder and inspected the returned generated source **only as inert text**, with no execution, media reconstruction, extraction of executable content, or redistribution of program, soundtrack or video. The generated source contains an execution wrapper; never run it simply because it looks like an emoji. The source README reports terminal video/audio playback; playback and compatibility are not independently validated here. No claim to own or have permission to redistribute the media.

## Mechanism and actual resource accounting

The builder first uses FFmpeg to downsample video to 80×30 at 30 fps, converts grayscale pixels to a binary mask, and compresses the packed frames with LZMA. Audio is trimmed, converted to mono, and encoded with AAC (two codec alternatives). Thus the first transformation is **lossy**, not lossless reconstruction of the original audiovisual source. Afterwards, a restricted-alphabet radix block representation and Unicode variation selectors carry the compressed assets and playback code, attached to an apparently single base glyph. The radix stage expands 13 bytes to 15 symbols (before padding), not compression; its integer capacity check is 123^15 > 256^13. The byte representation and code-point sequence carry the information, while ordinary rendering may obscure it. Playback uses local audio support or external players; a rendering failure or unavailable player is not a successful replay.

### Static inventory (read-only, this session)

The GitHub line-range retrieval returned text with the final line ending omitted: 4,899,146 UTF-8 bytes versus the 4,899,147-byte GitHub file listing. Counting code points without interpreting or executing the payload returned:

| Quantity | Count |
| --- | ---: |
| Basic variation selectors | 144,513 |
| Supplementary variation selectors | 1,116,393 |
| Total selectors | 1,260,906 |
| UTF-8 bytes occupied by selectors | 4,899,111 |
| Other code points in returned text (including BOM and wrapper) | 30 |

The selector bytes are about 99.9993% of the file size. Both the leading and trailing wrapper were structurally recognized, without decoding their body. Git blob identity is from GitHub metadata; an independent full-file hash and playback test were not performed. Exact counts apply to the inspected returned text. A single apparent glyph, code point, grapheme cluster, tokenizer unit, byte and bit are **different units**. Do not infer that any renderer actually displays this whole sequence successfully; the README itself warns of rendering problems.

## Where it transfers

- **Knowledge Beyond Enumeration / Generation and Extraction:** a many-to-one visible observation can erase almost all task-relevant distinctions while underlying states remain distinct; a decoder needs access to the right representation.
- **Structural Complexity Theory of Optimization:** cost of an encoded object is relative to the representation, observation interface and decoder. Apparent display length is not a valid proxy for representation complexity, compression, memory, or processing work.
- **Trustworthy agent interfaces / semantic fencing:** a visual approval preview is insufficient if underlying bytes can cause materially different actions. Treat hidden or ambiguous content as data, bind an authorization receipt to the exact canonical action and structured arguments, and reject a mismatch before effect. No invisible executable content is added to NIGHTFALL.

See the [representation-fiber method note and exact synthetic calibration](../external-methods/representation-fibers-20261218/README.md). This is a linked extension of the discovery graph and an evidence-bound design lesson, not a new theorem claim, attack toolkit, or certification promotion.
