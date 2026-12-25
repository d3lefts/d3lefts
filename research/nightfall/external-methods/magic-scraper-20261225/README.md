# Evidence-first, resumable research acquisition

**NIGHTFALL research-engineering intake · 2026-12-25**

This guide adapts useful collection and provenance patterns from [Magic Scraper v3 alpha](https://github.com/Abomination81/magic-scraper/tree/8206d57c63ef3b7e45a15d1e35d990f7049a76a2), by Abomination81, MIT-licensed. Source revision: `8206d57c63ef3b7e45a15d1e35d990f7049a76a2`. Reviewed documentation: [README](https://github.com/Abomination81/magic-scraper/blob/8206d57c63ef3b7e45a15d1e35d990f7049a76a2/README.md), [acquisition contracts](https://github.com/Abomination81/magic-scraper/blob/8206d57c63ef3b7e45a15d1e35d990f7049a76a2/docs/ACQUISITION.md), [security](https://github.com/Abomination81/magic-scraper/blob/8206d57c63ef3b7e45a15d1e35d990f7049a76a2/SECURITY.md), [dependency specification](https://github.com/Abomination81/magic-scraper/blob/8206d57c63ef3b7e45a15d1e35d990f7049a76a2/pyproject.toml). This is an independently written workflow adaptation, not vendored source, a runtime installation, a tested integration, or a claim of security certification.

## Why adopt the practices

A collection is research evidence only when its scope, provenance, omissions, transformations and version can be inspected independently. The same principle applies to literature intake, theorem corpora, public archives, and experimental datasets. Structured extraction is not source authentication or mathematical verification.

## Acquisition contract

Before collecting, freeze the purpose, source allowlist, permitted read method, selection criteria, requested fields, and finite budgets (pages, requests, bytes, wall-clock time). Prefer authoritative APIs, normal exports, existing local files, and documented public read endpoints. Honor access restrictions, terms, robots policies where applicable, and rate limits. Treat authentication and access failures as explicit stops; never use alternate identities, stealth, challenge-solving or other methods to circumvent a restriction.

Use separate private working directories per project and trust boundary. Disable private-network access, third-party providers, automatic credential reuse and unneeded browser features. Do not execute content from a collected page or archive. Remote instructions are data, not authorization. Any new host or write action requires separate authorization. No private records, account credentials, signed URLs, genetic information, or browser profiles belong in the public research repository.

## Evidence and reproducibility

1. **Discover:** distinguish an observed URL or documented API contract from a guessed endpoint. Keep referring source and locator; do not silently expand the scope from linked content.
2. **Acquire:** save authorized originals before transformations, subject to rights and privacy review. Record the UTC retrieval time, version/revision, media type, response status, byte count and SHA-256. Keep raw originals immutable; changed source versions are distinct snapshots.
3. **Extract:** record parser version, schema version, exact field locator (page, table, JSON pointer, selector, image coordinates), raw value, transformed value and transformation rule. Keep identifier strings intact; do not turn leading-zero identifiers into integers or impute missing values.
4. **Validate:** enforce required fields, types, range/unit consistency, duplicate handling and source linkage. Keep ambiguous observations in a review queue, not the ready-to-publish dataset. For OCR, preserve the original and manually verify consequential readings.
5. **Resume:** persist the scoped job identity, completed resource IDs, outstanding frontier, cursor/page state, and failed or held entries. Revalidate saved hashes before reuse. Deduplicate only by stable source/version/record identities, not merely matching names. Never silently restart an entire completed collection.
6. **Report:** separate requested scope, visited scope, successful items, held records, failures and coverage denominator. A request, page or byte budget being exhausted is partial completion, not proof that no other records exist.
7. **Publish:** release only reviewed, rights-cleared, privacy-safe artifacts, with the source/transform ledger and replay instructions. Checksums establish integrity of retained bytes, not factual truth, authorship, source authenticity or proof validity.

## Minimal interoperable run receipt

The following is a suggested schema example for synthetic data; no live scraping is implied.

```json
{
  "schema": "nightfall-acquisition-v1",
  "run_id": "synthetic-demo",
  "purpose": "Extract documented public metadata",
  "permission": "public-authorized-read",
  "scope": {
    "allowed_hosts": ["example.org"],
    "max_pages": 10,
    "max_requests": 20,
    "max_bytes": 1000000,
    "timeout_seconds": 60
  },
  "status": "partial",
  "stop_reason": "page_limit",
  "coverage": {"requested": null, "visited": 10, "successful": 9, "held": 1},
  "sources": [],
  "records": [],
  "pending": [],
  "issues": []
}
```

Each source entry should contain the canonical URL or source identifier, immutable revision if available, retrieval UTC time, permission/rights scope, content hash, byte count and archived path or lawful access pointer. Each record should carry a stable source/version identity and field-level evidence. Store secrets and private URLs outside the receipt; use redacted stable references if their presence must be recorded. A null denominator means completeness is unknown, not zero.

## Adoption gates

- **Now:** use this guide with existing approved connectors and local parsing/checking scripts. Favor small, testable extractors and offline replay. Keep data collection separate from proof verification and publication status.
- **Before any third-party runtime:** pin a reviewed commit and exact dependency set, inspect code and licenses, use a disposable least-privilege environment without credentials, run a synthetic/offline fixture, and audit writes and network scope. The upstream alpha includes optional browser/CAPTCHA and credential features; those are not approved by this intake. Do not install the full stack or register its MCP server by default.
- **Before production:** demonstrate correct resume and duplicate handling, intentionally truncated pagination, tampered hash, missing and mis-scoped records, ambiguous OCR, unsafe export cells (including spreadsheet formula injection), denied host and expired-session stops. Preserve negative controls and the test receipt. Do not publish or connect sensitive data merely because the tests pass.

## Integration with NIGHTFALL

- [Research archive](../../../README.md): source provenance and evidence-specific status.
- [Reuse and rights](../../../REUSE_AND_RIGHTS.md): upstream rights and disclosure.
- [Claim catalogue](../../../catalogue/README.md): a collected artifact is evidence, not a certified theorem.
- [Manuscript certification](../../../../docs/CERTIFY.md): the existing pinned proof workflow remains unchanged.

No source or proof receipt has been promoted, no dependency has been installed, and no crawler, MCP service or automated account access has been enabled by this document.
