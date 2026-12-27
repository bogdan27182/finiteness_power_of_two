#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-4}
case "${1:-paper}" in
  cache)
    exec lake exe cache get Mathlib.Analysis.Complex.JensenFormula \
      Mathlib.Tactic Mathlib.Analysis.Calculus.Taylor Mathlib.RingTheory.ZMod.UnitsCyclic \
      Mathlib.Algebra.Order.Floor.Div Mathlib.Combinatorics.Additive.PluenneckeRuzsa \
      Mathlib.Analysis.Calculus.Deriv.MeanValue Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv \
      Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds \
      Mathlib.Analysis.Subadditive Mathlib.Analysis.Convex.SpecificFunctions.Basic \
      Mathlib.Analysis.SpecialFunctions.Log.Deriv Mathlib.Analysis.SpecialFunctions.Log.Base \
      Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics Mathlib.Analysis.MeanInequalities
    ;;
  paper)
    lake build +CountingV3 +AuditSupport
    exec lake env lean Audit.lean
    ;;
  *) echo 'Usage: bash verify.sh [cache|paper]' >&2; exit 2 ;;
esac
