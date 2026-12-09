// Worker-safe ES module copy of registry/program.schema.json (a test keeps the two identical).
export const PROGRAM_SCHEMA = {
  "$schema": "https://json-schema.org/draft/2020-12/schema",
  "$id": "https://lean.directory/v1/schema/program",
  "title": "Lean Directory Program Attestation (inputs only)",
  "description": "What a builder submits in a PR as registry/programs/<programId>.json. It names the deployed program, the source commit, the exact verifiable-build configuration, and the function-to-spec refinements to check. It carries no results: the executable hash, theorem names, counts, axioms and digests exist only in the reproduction record that the trusted verify-programs workflow seals after building and proving at the pinned commit.",
  "type": "object",
  "additionalProperties": false,
  "required": [
    "schemaVersion",
    "programId",
    "cluster",
    "name",
    "repository",
    "proof"
  ],
  "properties": {
    "schemaVersion": {
      "const": 2
    },
    "programId": {
      "type": "string",
      "pattern": "^[1-9A-HJ-NP-Za-km-z]{32,44}$",
      "description": "Base58 program ID. Must also be the file name (<programId>.json)."
    },
    "cluster": {
      "enum": [
        "mainnet-beta",
        "devnet"
      ]
    },
    "name": {
      "type": "string",
      "minLength": 1,
      "maxLength": 80
    },
    "repository": {
      "type": "object",
      "additionalProperties": false,
      "required": [
        "url",
        "commit",
        "subDir",
        "programTarget",
        "buildConfig"
      ],
      "properties": {
        "url": {
          "type": "string",
          "pattern": "^https://github\\.com/[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$",
          "description": "Bare GitHub repository URL, no trailing slash, no /tree/ path."
        },
        "commit": {
          "type": "string",
          "pattern": "^[0-9a-f]{40}$"
        },
        "subDir": {
          "type": "string",
          "pattern": "^(\\.|[A-Za-z0-9_-][A-Za-z0-9_.-]*(/[A-Za-z0-9_-][A-Za-z0-9_.-]*)*)$",
          "description": "Program crate directory relative to the repository root (solana-verify build mount directory). Use . for the root.",
          "maxLength": 200
        },
        "programTarget": {
          "type": "string",
          "pattern": "^[a-z0-9_]{1,64}$",
          "description": "Cargo library name of the deployed program (solana-verify --library-name)."
        },
        "buildConfig": {
          "type": "object",
          "additionalProperties": false,
          "required": [
            "baseImage"
          ],
          "description": "Exactly what CI passes to the solana-verify build command. Any setting that changes the binary (features included) must be here, or the CI hash will not match the deployed program.",
          "properties": {
            "baseImage": {
              "type": "string",
              "pattern": "^[a-z0-9][a-z0-9._/-]{0,150}@sha256:[0-9a-f]{64}$",
              "description": "solana-verify build image pinned by digest. Must be listed in registry/solana-verify-images.mjs; other images are rejected."
            },
            "arch": {
              "enum": [
                "v0",
                "v1",
                "v2",
                "v3"
              ]
            },
            "cargoArgs": {
              "type": "array",
              "maxItems": 4,
              "items": {
                "type": "string",
                "maxLength": 600,
                "pattern": "^(--features|--no-default-features|--locked|[A-Za-z0-9_-]{1,64}(/[A-Za-z0-9_-]{1,64})?(,[A-Za-z0-9_-]{1,64}(/[A-Za-z0-9_-]{1,64})?){0,7})$"
              },
              "description": "Only --features <comma-separated features>, --no-default-features and --locked, each at most once. Everything else, --offline included, is rejected."
            }
          }
        }
      }
    },
    "proof": {
      "type": "object",
      "additionalProperties": false,
      "required": [
        "method",
        "crateDir",
        "refinements"
      ],
      "properties": {
        "method": {
          "enum": [
            "aeneas-core-extract"
          ],
          "description": "Must equal the mode reported by lean-solana prove."
        },
        "crateDir": {
          "type": "string",
          "pattern": "^(\\.|[A-Za-z0-9_-][A-Za-z0-9_.-]*(/[A-Za-z0-9_-][A-Za-z0-9_.-]*)*)$",
          "description": "Plain-Rust logic crate that lean-solana prove translates, relative to the repository root.",
          "maxLength": 200
        },
        "proofPackagePath": {
          "type": "string",
          "pattern": "^(\\.|[A-Za-z0-9_-][A-Za-z0-9_.-]*(/[A-Za-z0-9_-][A-Za-z0-9_.-]*)*)$",
          "description": "Optional directory of builder-written Lean refinement proofs, relative to the repository root.",
          "maxLength": 200
        },
        "customSpecPath": {
          "$ref": "#/$defs/leanFile",
          "description": "Author-supplied Lean spec file (lean-solana prove --spec-file), relative to the repository root. Required exactly when the refinements use author.<op> specs, which cannot be mixed with Lean Directory specs."
        },
        "refinements": {
          "type": "array",
          "minItems": 1,
          "maxItems": 64,
          "uniqueItems": true,
          "description": "Each Rust function and the spec it must refine. CI fails unless the runner reports a theorem for every pair.",
          "items": {
            "$ref": "#/$defs/refinementRequest"
          }
        }
      }
    },
    "coverage": {
      "type": "object",
      "additionalProperties": false,
      "properties": {
        "outOfScope": {
          "type": "array",
          "maxItems": 32,
          "items": {
            "type": "string",
            "minLength": 1,
            "maxLength": 200
          }
        }
      }
    }
  },
  "$defs": {
    "rustPath": {
      "type": "string",
      "pattern": "^[A-Za-z_][A-Za-z0-9_]*(::[A-Za-z_][A-Za-z0-9_]*)*$",
      "maxLength": 200
    },
    "specSlug": {
      "type": "string",
      "pattern": "^[a-z0-9][a-z0-9-]{1,40}\\.[a-z0-9][a-z0-9_-]{0,40}$"
    },
    "hash": {
      "type": "string",
      "pattern": "^[0-9a-f]{64}$"
    },
    "leanFile": {
      "type": "string",
      "pattern": "^[A-Za-z0-9_-][A-Za-z0-9_.-]*(/[A-Za-z0-9_-][A-Za-z0-9_.-]*)*\\.lean$",
      "maxLength": 200
    },
    "refinementRequest": {
      "type": "object",
      "additionalProperties": false,
      "required": [
        "function",
        "spec"
      ],
      "properties": {
        "function": {
          "$ref": "#/$defs/rustPath"
        },
        "spec": {
          "$ref": "#/$defs/specSlug"
        }
      }
    },
    "reproductionRecord": {
      "title": "CI reproduction record",
      "description": "Sealed only by the trusted verify-programs run (verifier code from the base branch) after one job built the program with solana-verify, proved every requested refinement with lean-solana prove, and read the live deployment. Stored at registry/programs/records/<programId>.json.",
      "type": "object",
      "additionalProperties": false,
      "required": [
        "schemaVersion",
        "input",
        "ciReproduced",
        "reproducedAt",
        "ciRunId",
        "ciRunUrl",
        "verifierCommit",
        "build",
        "deployment",
        "prove"
      ],
      "properties": {
        "schemaVersion": {
          "const": 2
        },
        "input": {
          "$ref": "#"
        },
        "ciReproduced": {
          "const": true
        },
        "reproducedAt": {
          "type": "string",
          "pattern": "^\\d{4}-\\d{2}-\\d{2}T\\d{2}:\\d{2}:\\d{2}(\\.\\d+)?Z$"
        },
        "ciRunId": {
          "type": "string",
          "pattern": "^[0-9]{1,20}$"
        },
        "ciRunUrl": {
          "type": "string",
          "pattern": "^https://github\\.com/[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+/actions/runs/[0-9]{1,20}$"
        },
        "verifierCommit": {
          "type": "string",
          "pattern": "^[0-9a-f]{40}$"
        },
        "build": {
          "type": "object",
          "additionalProperties": false,
          "required": [
            "solanaVerifyVersion",
            "baseImage",
            "mountPath",
            "libraryName",
            "cargoArgs",
            "arch",
            "executableHash"
          ],
          "properties": {
            "solanaVerifyVersion": {
              "type": "string",
              "pattern": "^[0-9]+\\.[0-9]+\\.[0-9]+$"
            },
            "baseImage": {
              "type": "string",
              "maxLength": 220
            },
            "mountPath": {
              "type": "string",
              "maxLength": 200
            },
            "libraryName": {
              "type": "string",
              "maxLength": 64
            },
            "cargoArgs": {
              "type": "array",
              "maxItems": 32,
              "items": {
                "type": "string",
                "maxLength": 200
              }
            },
            "arch": {
              "enum": [
                "v0",
                "v1",
                "v2",
                "v3",
                "default"
              ]
            },
            "executableHash": {
              "$ref": "#/$defs/hash"
            }
          }
        },
        "deployment": {
          "type": "object",
          "additionalProperties": false,
          "required": [
            "cluster",
            "programDataAddress",
            "lastDeploySlot",
            "onChainHash"
          ],
          "properties": {
            "cluster": {
              "enum": [
                "mainnet-beta",
                "devnet"
              ]
            },
            "programDataAddress": {
              "type": "string",
              "pattern": "^[1-9A-HJ-NP-Za-km-z]{32,44}$"
            },
            "lastDeploySlot": {
              "type": "integer",
              "minimum": 0
            },
            "onChainHash": {
              "$ref": "#/$defs/hash"
            }
          }
        },
        "prove": {
          "type": "object",
          "additionalProperties": false,
          "required": [
            "exitCode",
            "mode",
            "toolchains",
            "refinements",
            "sorryCount",
            "customAxiomCount",
            "axioms",
            "sourceSha256",
            "buildConfig"
          ],
          "properties": {
            "exitCode": {
              "const": 0
            },
            "mode": {
              "const": "aeneas-core-extract"
            },
            "toolchains": {
              "type": "object",
              "additionalProperties": false,
              "required": [
                "charon",
                "aeneas",
                "lean",
                "mathlib"
              ],
              "properties": {
                "charon": {
                  "type": "string",
                  "maxLength": 64
                },
                "aeneas": {
                  "type": "string",
                  "maxLength": 64
                },
                "lean": {
                  "type": "string",
                  "maxLength": 64
                },
                "mathlib": {
                  "type": "string",
                  "maxLength": 64
                }
              }
            },
            "refinements": {
              "type": "array",
              "minItems": 1,
              "maxItems": 64,
              "uniqueItems": true,
              "description": "Function-to-spec-to-theorem associations taken only from obligations the trusted runner reported as proven.",
              "items": {
                "type": "object",
                "additionalProperties": false,
                "required": [
                  "function",
                  "spec",
                  "theorem"
                ],
                "properties": {
                  "function": {
                    "$ref": "#/$defs/rustPath"
                  },
                  "spec": {
                    "$ref": "#/$defs/specSlug"
                  },
                  "theorem": {
                    "type": "string",
                    "pattern": "^[A-Za-z_][A-Za-z0-9_'.]{0,200}$"
                  }
                }
              }
            },
            "sorryCount": {
              "const": 0
            },
            "customAxiomCount": {
              "const": 0
            },
            "axioms": {
              "type": "array",
              "maxItems": 3,
              "uniqueItems": true,
              "items": {
                "enum": [
                  "propext",
                  "Quot.sound",
                  "Classical.choice"
                ]
              }
            },
            "sourceSha256": {
              "$ref": "#/$defs/hash",
              "description": "verification.sourceSha256 from the prove receipt."
            },
            "customSpec": {
              "type": "object",
              "additionalProperties": false,
              "required": [
                "path",
                "sha256"
              ],
              "description": "Present exactly when the input names proof.customSpecPath: that path and the sha256 of the bytes lean-solana prove linted and checked (receipt customSpec.sha256). The theorems state what this file says; Lean Directory did not write or review it.",
              "properties": {
                "path": {
                  "$ref": "#/$defs/leanFile"
                },
                "sha256": {
                  "$ref": "#/$defs/hash"
                }
              }
            },
            "buildConfig": {
              "type": "object",
              "additionalProperties": false,
              "required": [
                "features",
                "defaultFeatures"
              ],
              "description": "Logic crate features as cargo resolved them for the program build in the same run; lean-solana prove extracted with exactly these (--no-default-features --features <list>).",
              "properties": {
                "features": {
                  "type": "array",
                  "maxItems": 64,
                  "uniqueItems": true,
                  "items": {
                    "type": "string",
                    "pattern": "^[A-Za-z0-9_-]{1,64}$"
                  }
                },
                "defaultFeatures": {
                  "const": false
                }
              }
            }
          }
        }
      }
    }
  }
};

import { ALLOWED_BUILD_IMAGES } from './solana-verify-images.mjs';

export const PROGRAM_RECORD_SCHEMA = PROGRAM_SCHEMA.$defs.reproductionRecord;

// Result fields only the trusted CI run may write. Named so a PR that types them in gets a clear error.
export const CI_ONLY_FIELDS = [
  'theoremCount', 'theoremNames', 'theorem', 'sorryCount', 'customAxiomCount', 'axioms', 'sourceSha256',
  'mathlibRev', 'obligations', 'ciReproduced', 'reproducedAt', 'ciRunId', 'ciRunUrl', 'verifierCommit', 'status', 'verified',
  'provenFunctions', 'reproduceCmd', 'executableHash', 'onChainHash', 'deployment', 'lastDeploySlot',
  'customSpec', 'customSpecSha256', 'specSha256',
];

/** True for an author-supplied spec slug (`author.<op>`). No Lean Directory spec or family uses that prefix. */
export const isAuthorSpec = (slug) => typeof slug === 'string' && slug.startsWith('author.');

const typeOf = (v) => (v === null ? 'null' : Array.isArray(v) ? 'array' : Number.isInteger(v) ? 'integer' : typeof v);

/** Canonical JSON (sorted keys) for equality checks. */
export function canonicalJson(value) {
  if (Array.isArray(value)) return `[${value.map(canonicalJson).join(',')}]`;
  if (value && typeof value === 'object') {
    return `{${Object.keys(value).sort().map((k) => `${JSON.stringify(k)}:${canonicalJson(value[k])}`).join(',')}}`;
  }
  return JSON.stringify(value);
}

export const normPath = (p) => (p ?? '').replace(/^\.\/+/, '').replace(/\/+$/, '') || '.';

// Interprets the JSON Schema subset program.schema.json uses: type, const, enum, pattern, minimum,
// min/maxLength, required, properties, additionalProperties:false, items, min/maxItems, uniqueItems, $ref.
function check(schema, value, path, errors) {
  if (schema.$ref) {
    const target = schema.$ref === '#' ? PROGRAM_SCHEMA : PROGRAM_SCHEMA.$defs[schema.$ref.replace('#/$defs/', '')];
    return check(target, value, path, errors);
  }
  if ('const' in schema && canonicalJson(value) !== canonicalJson(schema.const)) {
    return errors.push(`${path} must equal ${JSON.stringify(schema.const)}`);
  }
  if (schema.enum && !schema.enum.includes(value)) return errors.push(`${path} must be one of ${schema.enum.join(', ')}`);
  const t = typeOf(value);
  if (schema.type && !(schema.type === t || (schema.type === 'number' && t === 'integer'))) {
    return errors.push(`${path} must be ${schema.type}`);
  }
  if (schema.minimum !== undefined && typeof value === 'number' && value < schema.minimum) errors.push(`${path} is below ${schema.minimum}`);
  if (t === 'string') {
    if (schema.minLength !== undefined && value.length < schema.minLength) errors.push(`${path} is too short`);
    if (schema.maxLength !== undefined && value.length > schema.maxLength) errors.push(`${path} is too long`);
    if (schema.pattern && !new RegExp(schema.pattern).test(value)) errors.push(`${path} has an invalid format`);
  }
  if (t === 'array') {
    if (schema.minItems !== undefined && value.length < schema.minItems) errors.push(`${path} needs at least ${schema.minItems} item(s)`);
    if (schema.maxItems !== undefined && value.length > schema.maxItems) errors.push(`${path} allows at most ${schema.maxItems} item(s)`);
    if (schema.uniqueItems && new Set(value.map(canonicalJson)).size !== value.length) errors.push(`${path} has duplicate items`);
    if (schema.items) value.forEach((v, i) => check(schema.items, v, `${path}[${i}]`, errors));
  }
  if (t === 'object') {
    for (const k of schema.required || []) if (!(k in value)) errors.push(`${path}.${k} is required`);
    for (const [k, v] of Object.entries(value)) {
      if (schema.properties?.[k]) check(schema.properties[k], v, `${path}.${k}`, errors);
      else if (schema.additionalProperties === false) errors.push(`${path}.${k} is not an allowed field`);
    }
  }
}

function findCiOnlyFields(value, path, found) {
  if (value && typeof value === 'object') {
    for (const [k, v] of Object.entries(value)) {
      if (CI_ONLY_FIELDS.includes(k)) found.push(`${path}.${k} is computed by CI and cannot be submitted`);
      findCiOnlyFields(v, `${path}.${k}`, found);
    }
  }
  return found;
}

/** Validate a PR-submitted attestation. Pass fileName to also check it is <programId>.json. */
export function validateProgramInput(input, { fileName } = {}) {
  const errors = findCiOnlyFields(input, '$', []);
  check(PROGRAM_SCHEMA, input, '$', errors);
  if (fileName !== undefined && input && fileName !== `${input.programId}.json`) {
    errors.push(`file name ${fileName} must be ${input.programId}.json`);
  }
  const bc = input?.repository?.buildConfig;
  if (typeof bc?.baseImage === 'string' && !ALLOWED_BUILD_IMAGES.has(bc.baseImage)) {
    errors.push('$.repository.buildConfig.baseImage is not in the audited image allowlist (registry/solana-verify-images.mjs)');
  }
  if (Array.isArray(bc?.cargoArgs)) errors.push(...cargoArgErrors(bc.cargoArgs));
  const sub = normPath(input?.repository?.subDir);
  const crate = normPath(input?.proof?.crateDir);
  if (typeof input?.repository?.subDir === 'string' && typeof input?.proof?.crateDir === 'string' && sub !== '.' && crate !== sub && !crate.startsWith(`${sub}/`)) {
    errors.push('$.proof.crateDir must be inside $.repository.subDir (the build only sees that directory)');
  }
  errors.push(...authorSpecErrors(input?.proof, '$.proof'));
  return { ok: errors.length === 0, errors };
}

// Author specs are all-or-none: in a mixed run an author file could redefine names a Lean Directory statement uses.
function authorSpecErrors(proof, at) {
  const refs = Array.isArray(proof?.refinements) ? proof.refinements : [];
  const authored = refs.filter((r) => isAuthorSpec(r?.spec)).length;
  const errors = [];
  if (authored && authored !== refs.length) errors.push(`${at}.refinements mixes author.* specs with Lean Directory specs; attest them separately`);
  if (authored && proof.customSpecPath === undefined) errors.push(`${at}.customSpecPath is required for author.* specs`);
  if (!authored && proof?.customSpecPath !== undefined) errors.push(`${at}.customSpecPath is only for author.* specs`);
  return errors;
}

// cargoArgs grammar: each of --features <list>, --no-default-features, --locked at most once.
function cargoArgErrors(args) {
  const errors = [];
  const seen = new Set();
  for (let i = 0; i < args.length; i++) {
    const a = args[i];
    if (!['--features', '--no-default-features', '--locked'].includes(a)) { errors.push(`$.repository.buildConfig.cargoArgs[${i}] is not an allowed flag`); continue; }
    if (seen.has(a)) errors.push(`$.repository.buildConfig.cargoArgs repeats ${a}`);
    seen.add(a);
    if (a === '--features') {
      const list = args[++i];
      if (typeof list !== 'string' || list.startsWith('-')) errors.push('$.repository.buildConfig.cargoArgs: --features needs a feature list');
    }
  }
  return errors;
}

/** The solana-verify build the trusted run performs for an input. The record's build must equal it. */
export function expectedBuild(input) {
  const { subDir, programTarget, buildConfig } = input.repository;
  return {
    baseImage: buildConfig.baseImage,
    mountPath: normPath(subDir),
    libraryName: programTarget,
    cargoArgs: buildConfig.cargoArgs ?? [],
    arch: buildConfig.arch ?? 'default',
  };
}

/** Validate a reproduction record: shape, plus that build, deployment and proofs all belong to its input. */
export function validateProgramRecord(record) {
  const errors = [];
  check(PROGRAM_RECORD_SCHEMA, record, '$', errors);
  if (errors.length) return { ok: false, errors };
  const { input, build, deployment, prove } = record;
  errors.push(...findCiOnlyFields(input, '$.input', []));
  for (const [k, v] of Object.entries(expectedBuild(input))) {
    if (canonicalJson(build[k]) !== canonicalJson(v)) errors.push(`$.build.${k} does not match the attested build config`);
  }
  if (record.ciRunUrl !== `https://github.com/kaylum54/lean-directory/actions/runs/${record.ciRunId}`) errors.push('$.ciRunUrl must be the lean-directory Actions run named by $.ciRunId');
  if (deployment.cluster !== input.cluster) errors.push('$.deployment.cluster does not match $.input.cluster');
  if (deployment.onChainHash !== build.executableHash) errors.push('$.deployment.onChainHash does not match $.build.executableHash');
  for (const r of input.proof.refinements) {
    const hit = prove.refinements.find((x) => x.function === r.function && x.spec === r.spec);
    if (!hit) errors.push(`no theorem for ${r.function} refining ${r.spec}`);
  }
  if (prove.refinements.length !== input.proof.refinements.length) errors.push('$.prove.refinements must cover exactly the requested refinements');
  errors.push(...authorSpecErrors(input.proof, '$.input.proof'));
  const specPath = input.proof.customSpecPath;
  if ((specPath === undefined) !== (prove.customSpec === undefined)) errors.push('$.prove.customSpec must be present exactly when $.input.proof.customSpecPath is');
  else if (specPath !== undefined && prove.customSpec.path !== specPath) errors.push('$.prove.customSpec.path does not match $.input.proof.customSpecPath');
  return { ok: errors.length === 0, errors };
}

/**
 * Seal a record from one trusted run. prove = the `lean-solana prove --json` receipt
 * ({ ok, mode, toolchains: { ..., mathlibRev }, buildConfig, obligations: [{ function, spec, theorem, status }],
 * verification: { ..., sourceSha256 } }, the PLAN receipt);
 * build = the solana-verify build result; deployment = the live ProgramData read in the same run;
 * logicFeatures = the logic crate's features as cargo resolved them for the program's sbf build, in the
 * same run. Refinements come only from obligations with status "proven". Throws on any gap.
 */
export function buildProgramRecord(input, { prove, build, deployment, logicFeatures }, { runId, runUrl, reproducedAt, verifierCommit }) {
  const inputCheck = validateProgramInput(input);
  if (!inputCheck.ok) throw new Error(`invalid input: ${inputCheck.errors.join('; ')}`);
  if (prove?.ok !== true) throw new Error('prove run did not pass (ok !== true)');
  if (prove.mode !== input.proof.method) throw new Error(`prove mode ${prove.mode} does not match proof.method ${input.proof.method}`);
  if (!Array.isArray(prove.obligations)) throw new Error('prove run reported no obligations');
  const refinements = input.proof.refinements.map((r) => {
    const hit = prove.obligations.find((o) => o?.function === r.function && o?.spec === r.spec && o?.status === 'proven');
    if (!hit) throw new Error(`prove run has no proven theorem for ${r.function} refining ${r.spec}`);
    return { function: hit.function, spec: hit.spec, theorem: hit.theorem };
  });
  // The prover must have extracted exactly the feature set the program build compiled the logic crate with
  // (passed as --no-default-features --features <resolved>), or a cfg(feature) body other than the deployed one was proven.
  const isNames = (a) => Array.isArray(a) && a.every((s) => typeof s === 'string');
  const bc = prove.buildConfig;
  if (!bc || typeof bc !== 'object' || !isNames(bc.features) || typeof bc.defaultFeatures !== 'boolean') {
    throw new Error('prove receipt has no valid buildConfig { features: string[], defaultFeatures: boolean }');
  }
  if (!isNames(logicFeatures)) throw new Error('no resolved logic crate features from the program build');
  const want = { features: [...new Set(logicFeatures)].sort(), defaultFeatures: false };
  const got = { features: [...new Set(bc.features)].sort(), defaultFeatures: bc.defaultFeatures };
  if (canonicalJson(got) !== canonicalJson(want)) {
    throw new Error(`prove run used features ${canonicalJson(got)} but the program build compiled the logic crate with ${canonicalJson(want)}`);
  }
  // Receipt keys per PLAN: the source hash lives under verification, the Mathlib revision under toolchains.
  const v = prove.verification ?? {};
  const tc = prove.toolchains ?? {};
  if (typeof v.sourceSha256 !== 'string' || !/^[0-9a-f]{64}$/.test(v.sourceSha256)) throw new Error('prove receipt has no verification.sourceSha256');
  if (typeof tc.mathlibRev !== 'string' || !tc.mathlibRev) throw new Error('prove receipt has no toolchains.mathlibRev');
  // The spec hash comes only from the receipt (the bytes prove checked); the path only from the input.
  const specPath = input.proof.customSpecPath;
  const cs = prove.customSpec;
  if (specPath !== undefined && !(typeof cs?.sha256 === 'string' && /^[0-9a-f]{64}$/.test(cs.sha256))) throw new Error('prove receipt has no customSpec.sha256 for the author spec file');
  if (specPath === undefined && cs !== undefined) throw new Error('prove receipt checked an author spec file the attestation does not name');
  const record = {
    schemaVersion: 2,
    input,
    ciReproduced: true,
    reproducedAt,
    ciRunId: String(runId),
    ciRunUrl: runUrl,
    verifierCommit,
    build,
    deployment,
    prove: {
      exitCode: v.lakeBuildExitCode,
      mode: prove.mode,
      toolchains: { charon: tc.charon, aeneas: tc.aeneas, lean: tc.lean, mathlib: tc.mathlibRev },
      refinements,
      sorryCount: v.sorryCount,
      customAxiomCount: v.customAxiomCount,
      axioms: v.axioms,
      sourceSha256: v.sourceSha256,
      buildConfig: want,
      ...(specPath !== undefined ? { customSpec: { path: specPath, sha256: cs.sha256 } } : {}),
    },
  };
  const recordCheck = validateProgramRecord(record);
  if (!recordCheck.ok) throw new Error(`reproduction rejected: ${recordCheck.errors.join('; ')}`);
  return record;
}

/** True when two records describe the same reproduction. Compares input, build, deployment and prove; run id, run URL, time and verifier revision are ignored on purpose. */
export function sameReproduction(a, b) {
  const core = (r) => canonicalJson({ input: r?.input, build: r?.build, deployment: r?.deployment, prove: r?.prove });
  return core(a) === core(b);
}

/** Pair an input with its record. The record is kept only if it is valid and was made from this exact input. */
export function programEntry(input, record = null) {
  const keep = record && validateProgramRecord(record).ok && canonicalJson(record.input) === canonicalJson(input);
  return { input, record: keep ? record : null };
}
