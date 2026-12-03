// Worker-safe ES module export of registry/tool.schema.json
export const TOOL_SCHEMA = {
  $schema: 'https://json-schema.org/draft/2020-12/schema',
  $id: 'https://lean.directory/v1/schema',
  title: 'Lean Directory Tool Manifest',
  description: 'Schema for submitting a curated or community Lean 4 + Solana verification tool to the permissionless Lean Directory API.',
  required: [
    'slug',
    'packageName',
    'version',
    'tier',
    'category',
    'summary',
    'license',
    'repository',
    'lean',
    'solana',
    'install',
  ],
  acceptanceRules: {
    sorryCount: 0,
    customAxiomCount: 0,
    allowedAxioms: ['propext', 'Quot.sound', 'Classical.choice', 'Lean.ofReduceBool', 'Lean.trustCompiler'],
    lakeBuildExitCode: 0,
    licenses: ['MIT', 'Apache-2.0', 'BSD-3-Clause'],
  },
  submissionGuide: 'https://github.com/kaylum54/lean-directory/blob/main/registry/CONTRIBUTING-TOOL.md',
};
