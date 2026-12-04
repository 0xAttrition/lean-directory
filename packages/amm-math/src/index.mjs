// @leansvm/amm-math entry point.
export * from "./constant-product.mjs";
export * from "./clmm.mjs";
import { CONSTANT_PRODUCT_MUTATIONS, CONSTANT_PRODUCT_THEOREMS } from "./constant-product.mjs";
import { CLMM_MUTATIONS, CLMM_THEOREMS } from "./clmm.mjs";

export const AMM_THEOREMS = Object.freeze([...CONSTANT_PRODUCT_THEOREMS, ...CLMM_THEOREMS]);
export const AMM_MUTATIONS = Object.freeze([...CONSTANT_PRODUCT_MUTATIONS, ...CLMM_MUTATIONS]);
