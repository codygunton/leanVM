module

public import ProverAsm.Whir.Open.Claims.Scale
public import ProverAsm.Whir.Open.Claims.Search
public import ProverAsm.Whir.Open.Terms.Join
public import ProverAsm.Whir.Open.Terms.Change
import ProverAsm.Heavy

/-!
# A turn of the claims' loop up to the pattern (x86-64)

`turn_found`: from directive 2584 with claim `i` next to 2777 or 2785: the claim's factors are written, their products are in `gamma` and in the lanes' factors, and the first pattern with its low factors is found or there is none.
`Built.set_claims`: the terms after a step that changes the `Vec` of one pattern's claims.
-/

namespace ProverAsm.Whir.Open.Claims

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit ProverAsm.Model.Whir.StackOpen
open ProverX64V3Clmul.Whir.ExtendTable (ExtendSpec)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier

set_option linter.unusedSectionVars false
set_option Elab.async false

attribute [local irreducible] claimsAfter openClaims openPowers equalBlocks

public section

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 m m' : MachineData} {k i ke j : Nat}
  {lines : Nat → BitVec 64 × Nat} {own own' x x' : List (BitVec 64 × Nat)} {e pt pw : BitVec 64 × Nat} {ct cw : Nat} {s0 st : MachineState} {calls : List LibSite} {q : BitVec 64}
  {Te : Model.Whir.StackOpen.Terms} {F : List E} {more more' L : List (Nat × Nat)}

/-- **A turn up to the pattern**, from directive 2584. -/
theorem turn_found (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hmal : MallocSpec rt Sr) (hx : ExtendSpec ke rt Sr) (hSr : Sr + (openFrame + 8) ≤ S) (hn : a.rest.length + 1 ≤ maxStackedClaims) (hi : i < a.rest.length)
    (h : AtClaim rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own i st.data) (hpc : st.pc = Host.addrOf (k + 2584)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ StageStop (openStage k calls) s0 z ∨ (Reaches s0 z ∧ ∃ σ2 own2 b q,
      AtPart rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ2 own2 i b (midTerms a i) (claimsAfter a (i + 1)).2.1.toList z.data ∧ reg z.data .rbp = BitVec.ofNat 64 10 ∧
      VecOfAt z.data.dmem (ofr m0 5296) q 120 8 (PatternAt z.data.dmem) (pats a i) ∧ Found k a i q z)) st := by
  refine (factors_all (calls := calls) E hmal hSr hi h hpc hr hn).bind fun z hz ↦ ?_
  rcases hz with hz | ⟨r1, p1, σ1, b, h1⟩
  · exact .done _ (.inl hz)
  refine (append_gamma (calls := calls) E hx hSr hn hi h1 p1 r1).bind fun z hz ↦ ?_
  rcases hz with hz | ⟨r2, p2, σ2, own2, h2⟩
  · exact .done _ (.inl hz)
  refine (append_lanes (calls := calls) E hx hSr hn hi h2 p2 r2).bind fun z hz ↦ ?_
  rcases hz with hz | ⟨r3, p3, σ3, own3, h3, h3a, h3b⟩
  · exact .done _ (.inl hz)
  refine (scale_all E hn hi h3 h3a h3b p3 r3).bind fun z ⟨r4, p4, h4, h4a⟩ ↦ ?_
  exact (search E hn hi h4 h4a p4 r4).mono fun z ⟨r5, h5, h5a, q, h5b, h5c⟩ ↦ .inr ⟨r5, σ3, own3, b, q, h5, h5a, h5b, h5c⟩

/-- The claim joins pattern `j`. -/
theorem addClaim_join (h : FirstAt (pats a i) (lowF a i) j) : ∃ hj : j < (pats a i).length, addClaim (pats a i) (lowF a i) i = (pats a i).set j { (pats a i)[j] with claims := (pats a i)[j].claims ++ [i] } := by
  obtain ⟨hj, -⟩ := id h
  refine ⟨hj, ?_⟩
  rw [addClaim, find_first h]
  refine List.ext_getElem (by simp) fun l h1 h2 ↦ ?_
  simp only [List.getElem_mapIdx, List.getElem_set]
  by_cases e : l = j
  · subst e
    simp only [↓reduceIte]
  · rw [ite_eq_right e, ite_eq_right (Ne.symm e)]

/-- No pattern has the claim's low factors: a new one. -/
theorem addClaim_new (h : ∀ j (h : j < (pats a i).length), (pats a i)[j].factors ≠ lowF a i) : addClaim (pats a i) (lowF a i) i = pats a i ++ [{ factors := lowF a i, claims := [i], low := table (lowF a i), active := #[] }] := by
  rw [addClaim, find_none h]

/-- **Other claims in pattern `j`**: a step that changes the `Vec` of them in the patterns' buffer, which is at `q`, and their block. -/
theorem _root_.ProverAsm.Whir.Open.Built.set_claims (B : Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own x Te F more m) (hv : VecOfAt m.dmem (ofr m0 5296) q 120 8 (PatternAt m.dmem) Te.patterns)
    (hj : j < Te.patterns.length) (hk : CallKept rt S σ T pool wp tb cell sc openFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ'' lines own' m')
    (hs : Same m0 a.ps L (own.filter (· ∉ x ++ (vecBlock m.dmem (ofr m0 5296) 120 ++ vecBlock m.dmem (off (off q (120 * j)) 24) 8))) m.dmem m'.dmem) (hL : keepsBut L 48 72 = true) (hc : clear L 5296 24 = true)
    (hh : Hole m.dmem m'.dmem q (120 * Te.patterns.length) (120 * j + 24) (120 * j + 48))
    (hw : Swaps own own' x x' (vecBlock m.dmem (ofr m0 5296) 120 ++ vecBlock m.dmem (off (off q (120 * j)) 24) 8) (vecBlock m'.dmem (ofr m0 5296) 120 ++ vecBlock m'.dmem (off (off q (120 * j)) 24) 8))
    {cs : List Nat} (ha : ∃ p, VecOfAt m'.dmem (off (off q (120 * j)) 24) p 8 8 (UsizeAt m'.dmem) cs) (hm : ∀ w ∈ more', OfrWord m0 w.1 w.2 m') :
    Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ'' own' x' { Te with patterns := Te.patterns.set j { Te.patterns[j] with claims := cs } } F more' m' ∧
      VecOfAt m'.dmem (ofr m0 5296) q 120 8 (PatternAt m'.dmem) (Te.patterns.set j { Te.patterns[j] with claims := cs }) := by
  have hb := hv.base j rfl
  have he : Eqs m.dmem m'.dmem (ofr m0 5296) 24 := Eqs.ofFrame hs.frame hc (by decide)
  have hb' : elemAt m'.dmem (ofr m0 5296) j = off q (120 * j) := (elemAt_same he j).trans hb
  have pm : ∀ {c v r : List (BitVec 64 × Nat)}, (c ++ (v ++ r)).Perm ((v ++ c) ++ r) := fun {c v r} ↦ by
    rw [List.append_assoc]
    exact perm_swap _ _ _
  have ho : (patternsBlocks m.dmem (ofr m0 5296) Te.patterns.length).Perm ((vecBlock m.dmem (ofr m0 5296) 120 ++ vecBlock m.dmem (off (off q (120 * j)) 24) 8) ++ claimsRest m.dmem (ofr m0 5296) j Te.patterns.length) :=
    hb ▸ (claims_perm m.dmem (ofr m0 5296) hj).trans pm
  have hnd := (List.nodup_append.mp ((List.nodup_append.mp ((((patterns_perm m.dmem (ofr m0 5248) _ Te.rings.length).append_right (vecBlock m.dmem (ofr m0 11864) 24)).append_left x).nodup_iff.mp B.busy_nodup)).2.1)).1
  rw [ofr_off] at hnd
  have hpx := B.pats
  have hR : OwnSame (claimsRest m.dmem (ofr m0 5296) j Te.patterns.length) m.dmem m'.dmem := hs.held.sub fun c hc ↦ by
    have h1 := ho.mem_iff.mpr (List.mem_append_right _ hc)
    refine List.mem_filter.mpr ⟨(hpx c h1).1, decide_eq_true fun hx ↦ (List.mem_append.mp hx).elim (hpx c h1).2 fun hx ↦ ?_⟩
    exact (List.nodup_append.mp (ho.nodup_iff.mp (List.nodup_append.mp hnd).1)).2.2 c hx c hc rfl
  obtain ⟨t1, t2⟩ := patterns_claims hv hj he hh hR (hb ▸ ha)
  refine ⟨B.set_patterns hk hs hL hw ho ?_ ⟨q, t1⟩ hm, t1⟩
  rw [List.length_set, ← t2]
  exact hb' ▸ (claims_perm m'.dmem (ofr m0 5296) hj).trans pm

end

#guard_axioms turn_found
#guard_axioms Built.set_claims

end ProverAsm.Whir.Open.Claims
