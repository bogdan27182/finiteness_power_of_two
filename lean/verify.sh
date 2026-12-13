#!/usr/bin/env bash
# Build the Lean proofs and run the axiom audit.
set -euo pipefail
cd -- "$(dirname -- "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"

case "${1:-paper}" in
  cache)
    # List the Mathlib imports explicitly so a full Mathlib build is unnecessary.
    modules=(
    Mathlib.Algebra.Order.Floor.Div
    Mathlib.Analysis.Calculus.Deriv.MeanValue
    Mathlib.Analysis.Calculus.Taylor
    Mathlib.Analysis.Convex.SpecificFunctions.Basic
    Mathlib.Analysis.SpecialFunctions.Integrals.Basic
    Mathlib.Analysis.SpecialFunctions.Log.Base
    Mathlib.Analysis.SpecialFunctions.Log.Basic
    Mathlib.Analysis.SpecialFunctions.Log.Deriv
    Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
    Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
    Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
    Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
    Mathlib.Analysis.Subadditive
    Mathlib.Combinatorics.Additive.PluenneckeRuzsa
    Mathlib.Computability.DFA
    Mathlib.Data.Nat.BitIndices
    Mathlib.Data.Set.Finite.List
    Mathlib.MeasureTheory.Group.Convolution
    Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
    Mathlib.MeasureTheory.Measure.Haar.Basic
    Mathlib.NumberTheory.Padics.PadicVal.Basic
    Mathlib.NumberTheory.Padics.ProperSpace
    Mathlib.NumberTheory.Padics.RingHoms
    Mathlib.Probability.Distributions.Uniform
    Mathlib.Probability.ProductMeasure
    Mathlib.RingTheory.ZMod.UnitsCyclic
    Mathlib.Tactic
    )
    exec lake exe cache get "${modules[@]}"
    ;;
  paper)
    lake build +Paper +AuditSupport
    exec lake env lean AuditPaper.lean
    ;;
  -h|--help|help) echo 'bash verify.sh [cache|paper]' ;;
  *) echo 'bash verify.sh [cache|paper]' >&2; exit 2 ;;
esac
