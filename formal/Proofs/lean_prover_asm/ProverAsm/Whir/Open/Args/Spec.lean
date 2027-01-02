module

public import ProverAsm.Whir.Open.RingTerms.Last
public import ProverAsm.Whir.Open.Args.Walks
import all ProverAsm.Whir.Open.Args.Walks
import ProverAsm.Whir.Open.Blocks.Spec
import ProverAsm.Heavy

/-!
# The arguments of the recursive prover (x86-64)

`args_made`: from directive 3542 (`AtTable`) to 3574 (`AtRecArgs`). `basis_moved`: to 3559, the basis is at 480. `terms_move`: the header of the terms in another place. The lanes' factors are freed; they always have a block.
-/

namespace ProverAsm.Whir.Open.Args

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit ProverAsm.Model.Whir.StackOpen ProverAsm.Whir.Open.RingTerms
open ProverAsm.Whir.Open.Claims (go_reg go_word eqN vecBlock_one)
open ProverAsm.Bus.X64 (wordAt_of_usizeAt usizeAt_of_wordAt)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier

set_option linter.unusedSectionVars false
set_option Elab.async false

attribute [local irreducible] openClaims openPowers equalBlocks openBasis

@[expose] public section

/-- **Directive 3559**: the basis is at 480, its terms at 504 too; the lanes' factors still have their block. -/
structure AtMoved [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : OpenArgs) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat)
    (e pt pw : BitVec 64 × Nat) (ct cw : Nat) (σ' : RtState) (own : List (BitVec 64 × Nat)) (t : BitVec 64 × Nat) (m : MachineData) : Prop where
  built : Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own [t] (openBasis a).terms (openLanes a).toList [(480, (openBasis a).a.size), (488, t.1.toNat), (496, (openBasis a).a.size)] m
  moved : Moves m.dmem m.dmem (ofr m0 5248) (ofr m0 504) 136
  table : EsAt m.dmem t.1 (openBasis a).a.toList
  block : t.2 = 24 * (openBasis a).a.size ∧ t.1.toNat % 8 = 0
  r15 : reg m .r15 = a.stackVec
  rbp : (reg m .rbp).toNat = a.μ

end

public section

section
variable {d : DataMem} {p q : BitVec 64} {T : Model.Whir.StackOpen.Terms}

/-- **The header of the terms in another place.** -/
theorem terms_move (h : TermsAt d p T) (he : Moves d d p q 136) : TermsAt d q T ∧ ∀ np nr, termsBlocks d q np nr = termsBlocks d p np nr := by
  obtain ⟨⟨p1, h1⟩, ⟨p2, h2⟩, ⟨p3, h3⟩, ⟨p4, h4⟩, ⟨p5, h5⟩, h6, h7⟩ := h
  refine ⟨⟨⟨p1, h1.keep (he.mono (by omega)) fun _ _ h ↦ h⟩, ⟨p2, h2.keep (he.sub (by omega)) fun _ _ h ↦ h⟩, ⟨p3, h3.keep (he.sub (by omega)) fun _ _ h ↦ h⟩, ⟨p4, h4.keep (he.sub (by omega)) fun _ _ h ↦ h⟩, ⟨p5, h5.keep (he.sub (by omega)) fun _ _ h ↦ h⟩,
    (he.sub (by omega)).usize h6, (he.sub (by omega)).usize h7⟩, fun np nr ↦ ?_⟩
  unfold termsBlocks
  simp only [vecBlock_same (he.mono (k := 24) (by omega)), vecBlock_same (he.sub (o := 24) (k := 24) (by omega)), vecBlock_same (he.sub (o := 48) (k := 24) (by omega)), vecBlock_same (he.sub (o := 72) (k := 24) (by omega)), vecBlock_same (he.sub (o := 96) (k := 24) (by omega)),
    elemAt_same (he.sub (o := 48) (k := 24) (by omega)), elemAt_same (he.sub (o := 72) (k := 24) (by omega))]

/-- Two equal words have equal bytes. -/
theorem moves_word {d' : DataMem} {v : Nat} (hv : v < 2 ^ 64) (h : WordAt d p 8 v) (h' : WordAt d' q 8 v) : Moves d d' p q 8 := fun i hi ↦ by
  have h1 := (usizeAt_of_wordAt h hv).2
  have h2 := (usizeAt_of_wordAt h' hv).2
  have hl : i < (LeanVM.Protocol.KeccakHash.wordBytes v.toUInt64).length := by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hi
  exact (h2 i hl).trans (h1 i hl).symm

theorem moves_words {d' : DataMem} {n : Nat} (h : ∀ j < n, Moves d d' (off p (8 * j)) (off q (8 * j)) 8) : Moves d d' p q (8 * n) := fun i hi ↦ by
  have := h (i / 8) (by omega) (i % 8) (by omega)
  rwa [off, off, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod] at this

end

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 m : MachineData} {k : Nat}
  {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {e pt pw : BitVec 64 × Nat} {ct cw : Nat} {s0 st : MachineState} {t : BitVec 64 × Nat}

theorem basis_rings (b1 : 16 ≤ a.μ) : (openBasis a).terms.rings.length = 1 := by rw [← ringed_all b1]; rfl

/-- The cut at 3542 as the terms half built. -/
theorem _root_.ProverAsm.Contract.Whir.AtTable.built (b1 : 16 ≤ a.μ) (h : AtTable rt S σ T pool wp tb cell sc a m0 σ' own m lines e pt pw ct cw t) :
    Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own [t] (openBasis a).terms (openLanes a).toList [(160, (openBasis a).a.size), (80, t.1.toNat), (48, (openBasis a).a.size)] m := by
  have hm := h.mid
  rw [← basis_rings b1, ← List.singleton_append] at hm
  exact ⟨hm, h.terms, h.lanes⟩

/-- A word of the frame is there, whatever it is. -/
theorem frame_word (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hk : CallKept rt S σ T pool wp tb cell sc openFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines own m) {o : Nat} (ho : o + 8 ≤ openFrame) : OfrWord m0 o (wordOf m.dmem (ofr m0 o) 8) m := by
  have hS := E.stack
  refine ⟨fun i hi ↦ hk.stk_map E.home ?_, rfl⟩
  rw [show ofr m0 o + BitVec.ofNat 64 i = slot m0 openFrame (o + i) by rw [ofr, slot, BitVec.add_assoc, ← BitVec.ofNat_add]]
  exact (slot_cases E.home E.args (F := openFrame) (by omega) (o := o + i) (by omega)).2.2 (by omega)

/-- **The basis goes to its place**, from directive 3542 to 3559. -/
theorem basis_moved (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (h : AtTable rt S σ T pool wp tb cell sc a m0 σ' own st.data lines e pt pw ct cw t) (hpc : st.pc = Host.addrOf (k + 3542)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ z.pc = Host.addrOf (k + 3559) ∧ AtMoved rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own t z.data) st := by
  have hF : openFrame = 18056 := rfl
  have hS := E.stack
  have b1 := (Blocks.stack_facts E.pre).1
  have B : Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own [t] (openBasis a).terms (openLanes a).toList [(160, (openBasis a).a.size), (80, t.1.toNat), (48, (openBasis a).a.size)] st.data := h.built b1
  have hto : t ∈ own := B.mid.held _ (List.mem_append_left _ List.mem_cons_self)
  let wv : Nat → BitVec 64 := fun j ↦ BitVec.ofNat 64 (wordOf st.data.dmem (ofr m0 (5248 + 8 * j)) 8)
  have W : ∀ j < 17, OfrWord m0 (5248 + 8 * j) (wordOf st.data.dmem (ofr m0 (5248 + 8 * j)) 8) st.data := fun j hj ↦ frame_word (o := 5248 + 8 * j) E h.mid.kept (by omega)
  have V := fun {o v : Nat} (i : Nat) (h : [(160, (openBasis a).a.size), (80, t.1.toNat), (48, (openBasis a).a.size)][i]? = some (o, v)) ↦ B.word (o := o) (v := v) (List.mem_of_getElem? h)
  have hsz := (V (o := 160) (v := (openBasis a).a.size) 0 rfl).lt
  let g := ghosts m0 openFrame [wv 0, wv 1, wv 2, wv 3, wv 4, wv 5, wv 6, wv 7, wv 8, wv 9, wv 10, wv 11, wv 12, wv 13, wv 14, wv 15, wv 16, BitVec.ofNat 64 (openBasis a).a.size, t.1, BitVec.ofNat 64 (openBasis a).a.size]
  have hrs : uA.regions g = frameReg m0 openFrame 16 :: [] := rfl
  refine built_go E B [] (fun _ hb ↦ (nomatch hb)) zA hrs trivial .nil hpc rfl trivial
    ⟨word_in (n := 16) (o := 5248) (W 0 (by decide)) (natW (wordOf_lt_pow _ _ 8)), word_in (n := 16) (o := 5256) (W 1 (by decide)) (natW (wordOf_lt_pow _ _ 8)), word_in (n := 16) (o := 5264) (W 2 (by decide)) (natW (wordOf_lt_pow _ _ 8)), word_in (n := 16) (o := 5272) (W 3 (by decide)) (natW (wordOf_lt_pow _ _ 8)), word_in (n := 16) (o := 5280) (W 4 (by decide)) (natW (wordOf_lt_pow _ _ 8)), word_in (n := 16) (o := 5288) (W 5 (by decide)) (natW (wordOf_lt_pow _ _ 8)), word_in (n := 16) (o := 5296) (W 6 (by decide)) (natW (wordOf_lt_pow _ _ 8)), word_in (n := 16) (o := 5304) (W 7 (by decide)) (natW (wordOf_lt_pow _ _ 8)), word_in (n := 16) (o := 5312) (W 8 (by decide)) (natW (wordOf_lt_pow _ _ 8)), word_in (n := 16) (o := 5320) (W 9 (by decide)) (natW (wordOf_lt_pow _ _ 8)), word_in (n := 16) (o := 5328) (W 10 (by decide)) (natW (wordOf_lt_pow _ _ 8)), word_in (n := 16) (o := 5336) (W 11 (by decide)) (natW (wordOf_lt_pow _ _ 8)), word_in (n := 16) (o := 5344) (W 12 (by decide)) (natW (wordOf_lt_pow _ _ 8)), word_in (n := 16) (o := 5352) (W 13 (by decide)) (natW (wordOf_lt_pow _ _ 8)), word_in (n := 16) (o := 5360) (W 14 (by decide)) (natW (wordOf_lt_pow _ _ 8)), word_in (n := 16) (o := 5368) (W 15 (by decide)) (natW (wordOf_lt_pow _ _ 8)), word_in (n := 16) (o := 5376) (W 16 (by decide)) (natW (wordOf_lt_pow _ _ 8)),
      word_in (n := 16) (V (o := 160) (v := (openBasis a).a.size) 0 rfl) (natW hsz), word_in (n := 16) (V (o := 80) (v := t.1.toNat) 1 rfl) rfl, word_in (n := 16) (V (o := 48) (v := (openBasis a).a.size) 2 rfl) (natW hsz), trivial⟩
    trivial trivial trivial trivial ⟨trivial, trivial⟩ hr ⟨fun z hl hz hK ↦ ?_, trivial⟩
  obtain ⟨-, k2, -⟩ := hK (o := 8) (f' := openFrame) [(0, 488, 648)] (by decide +kernel) (Nat.add_comm _ _) (by decide +kernel) (frame_writes (by decide +kernel))
  have B2 := B.leaf (more' := []) hK (fun _ hb ↦ (nomatch hb)) [(0, 488, 648)] (by decide +kernel) (by decide +kernel) (frame_writes (by decide +kernel)) (by decide +kernel) rfl (fun _ h ↦ (nomatch h))
  have X : ∀ j, j < 17 → OfrWord m0 (504 + 8 * j) (wordOf st.data.dmem (ofr m0 (5248 + 8 * j)) 8) z.data := fun j hj ↦ match j, hj with
    | 0, _ => go_word hrs hl 504 (.var 18) (by decide +kernel) (natW (wordOf_lt_pow _ _ 8))
    | 1, _ => go_word hrs hl 512 (.var 19) (by decide +kernel) (natW (wordOf_lt_pow _ _ 8))
    | 2, _ => go_word hrs hl 520 (.var 20) (by decide +kernel) (natW (wordOf_lt_pow _ _ 8))
    | 3, _ => go_word hrs hl 528 (.var 21) (by decide +kernel) (natW (wordOf_lt_pow _ _ 8))
    | 4, _ => go_word hrs hl 536 (.var 22) (by decide +kernel) (natW (wordOf_lt_pow _ _ 8))
    | 5, _ => go_word hrs hl 544 (.var 23) (by decide +kernel) (natW (wordOf_lt_pow _ _ 8))
    | 6, _ => go_word hrs hl 552 (.var 24) (by decide +kernel) (natW (wordOf_lt_pow _ _ 8))
    | 7, _ => go_word hrs hl 560 (.var 25) (by decide +kernel) (natW (wordOf_lt_pow _ _ 8))
    | 8, _ => go_word hrs hl 568 (.var 26) (by decide +kernel) (natW (wordOf_lt_pow _ _ 8))
    | 9, _ => go_word hrs hl 576 (.var 27) (by decide +kernel) (natW (wordOf_lt_pow _ _ 8))
    | 10, _ => go_word hrs hl 584 (.var 28) (by decide +kernel) (natW (wordOf_lt_pow _ _ 8))
    | 11, _ => go_word hrs hl 592 (.var 29) (by decide +kernel) (natW (wordOf_lt_pow _ _ 8))
    | 12, _ => go_word hrs hl 600 (.var 30) (by decide +kernel) (natW (wordOf_lt_pow _ _ 8))
    | 13, _ => go_word hrs hl 608 (.var 31) (by decide +kernel) (natW (wordOf_lt_pow _ _ 8))
    | 14, _ => go_word hrs hl 616 (.var 32) (by decide +kernel) (natW (wordOf_lt_pow _ _ 8))
    | 15, _ => go_word hrs hl 624 (.var 33) (by decide +kernel) (natW (wordOf_lt_pow _ _ 8))
    | 16, _ => go_word hrs hl 632 (.var 34) (by decide +kernel) (natW (wordOf_lt_pow _ _ 8))
    | n + 17, h => absurd h (by omega)
  have he : Eqs st.data.dmem z.data.dmem (ofr m0 5248) 136 := Eqs.ofFrame k2.frame (by decide +kernel) (by decide)
  have hmv : Moves st.data.dmem z.data.dmem (ofr m0 5248) (ofr m0 504) (8 * 17) := moves_words fun j hj ↦ by
    rw [ofr_off, ofr_off]
    exact moves_word (wordOf_lt_pow _ _ 8) (W j hj) (X j hj)
  refine .done _ ⟨hz, hl.2.2, ((B2.add (go_word hrs hl 496 (.var 37) (n := (openBasis a).a.size) (by decide +kernel) (natW hsz))).add (go_word hrs hl 488 (.var 36) (n := t.1.toNat) (by decide +kernel) rfl)).add (go_word hrs hl 480 (.var 35) (n := (openBasis a).a.size) (by decide +kernel) (natW hsz)),
    fun i hi ↦ (hmv i hi).trans (he i hi).symm, Eqs.es (fun i hi ↦ k2.held t (List.mem_filter.mpr ⟨hto, rfl⟩) _ (inRange_lt' (by rw [Array.length_toList] at hi; rw [h.block.1]; exact hi))) h.table, h.block, go_reg hl .r15 (.reg .r15) (by decide +kernel) h.r15,
    (congrArg BitVec.toNat (go_reg hl .rbp (.reg .rbp) (by decide +kernel) rfl)).trans h.rbp⟩

/-- **The lanes' factors are freed and the arguments are there**, from directive 3559 to 3574. -/
theorem args_loaded (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hfree : FreeSpec rt Sr) (hSr : Sr + (openFrame + 8) ≤ S) (hsz : 0 < (openBasis a).a.size) (h : AtMoved rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own t st.data)
    (hpc : st.pc = Host.addrOf (k + 3559)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ z.pc = Host.addrOf (k + 3574) ∧ ∃ σ2 own2, AtRecArgs rt S σ T pool wp tb cell sc a m0 σ2 own2 z.data lines e pt pw ct cw) st := by
  have hF : openFrame = 18056 := rfl
  have hS := E.stack
  obtain ⟨b1, b2, -⟩ := Blocks.stack_facts E.pre
  have B := h.built
  have hr1 := basis_rings b1
  obtain ⟨lp, hv⟩ := id B.lanes
  obtain ⟨⟨lc, c0, c1, c2⟩, c3, -⟩ := id hv
  have hlen : 0 < (openLanes a).toList.length := by
    rw [Array.length_toList, openLanes_eq, (extendTable_getD _ _).1]
    have := Nat.two_pow_pos (ringLane a).length
    omega
  have hlb : vecBlock st.data.dmem (ofr m0 11864) 24 = [(lp, 24 * lc)] := vecBlock_one c0 c3 (by omega)
  have hbh := B.held (b := (lp, 24 * lc)) (List.mem_append_right _ (by rw [hlb]; exact List.mem_cons_self))
  have hnd := B.busy_nodup
  unfold builtBlocks at hnd
  rw [hlb, ← List.append_assoc] at hnd
  have hns := List.nodup_append.mp hnd
  have hfs : "free" ∈ runtimeSyms := by simp [runtimeSyms]
  have hgot := clr_got E (kept_clr E.home (by omega) B.mid.kept) hfs
  rw [ofr_off] at c3
  let g := ghosts m0 openFrame [gotAddr "free", BitVec.ofNat 64 lc, lp]
  have hrs : uB.regions g = frameReg m0 openFrame 16 :: [(gotAddr "free", 8)] := rfl
  have e0 : CmpOp.eq.apply .W64 (BitVec.ofNat 64 lc) (BitVec.ofNat 64 0) = false := by rw [eqN (by omega) (by decide)]; exact decide_eq_false (by omega)
  refine built_go E B [] (fun _ hb ↦ (nomatch hb)) zB hrs ⟨hgot.1, trivial⟩ (List.pairwise_singleton _ _) hpc rfl trivial
    ⟨word_in (n := 16) (o := 11864) (wordAt_of_usizeAt c0) (natW (by omega)), word_in (n := 16) (o := 11872) (wordAt_of_usizeAt c3) rfl, (by show WordAt _ (gotAddr "free" + 0#64) 8 _; rw [BitVec.add_zero]; exact hgot.2), trivial⟩
    ⟨rfl, trivial⟩ trivial trivial trivial ⟨trivial, rfl, trivial⟩ hr ⟨fun z hl _ _ ↦ absurd (e0.symm.trans hl.2.1.1) (by decide), fun c hl hz hK ↦ ?_, trivial⟩
  obtain ⟨k1, s1⟩ := leaf_call hK [(0, 0, 8)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have mf : ∀ {b'}, b' ∈ own.filter (· ≠ (lp, 24 * lc)) ↔ b' ∈ own ∧ b' ≠ (lp, 24 * lc) := fun {b'} ↦ by simp [List.mem_filter]
  refine (eventually_reaches (free_step E.home E.args hfree hSr (by decide) (by decide) k1 hbh.1 hl.2.2.1 (go_reg hl .rdi (.var 20) (by decide +kernel) rfl) (R := fun r ↦ r.pc = Host.addrOf (k + 3564) ∧ (∀ g, calleeSaved g = true → reg r.data g = reg c.data g) ∧
    ∃ σ2, CallKept rt S σ T pool wp tb cell sc openFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ2 lines (own.filter (· ≠ (lp, 24 * lc))) r.data ∧ Same m0 a.ps [] (own.filter (· ≠ (lp, 24 * lc))) c.data.dmem r.data.dmem)
      fun r σ2 hpc2 hk2 hsv hfr how hps ↦ .done _ ⟨hpc2.trans hl.2.2.2, hsv, σ2, hk2, hfr, how, hps⟩)).bind fun r ⟨⟨hpc2, hsv, σ2, hk2, s2⟩, hr2⟩ ↦ ?_
  have s12 : Same m0 a.ps (frOf [(0, 0, 8)] ++ []) (own.filter (· ≠ (lp, 24 * lc))) st.data.dmem r.data.dmem := Same.trans ⟨s1.frame, s1.held.sub fun b hb ↦ (mf.mp hb).1, s1.state⟩ s2 fun _ h ↦ h
  have L := fun {o v : Nat} (i : Nat) (h : (openLate a)[i]? = some (o, v)) ↦ B.late (o := o) (v := v) (List.mem_of_getElem? h)
  let g2 := ghosts m0 openFrame [BitVec.ofNat 64 a.μ, a.stackVec, a.ps, a.config, a.data]
  have hrs2 : uC.regions g2 = frameReg m0 openFrame 16 :: [] := rfl
  refine kept_go E hk2 [] (fun _ hb ↦ (nomatch hb)) zC hrs2 trivial .nil hpc2 rfl
    ⟨(hsv .rbp rfl).trans (go_reg hl .rbp (.reg .rbp) (by decide +kernel) ((ofW _).symm.trans (congrArg _ h.rbp))), (hsv .r15 rfl).trans (go_reg hl .r15 (.reg .r15) (by decide +kernel) h.r15), trivial⟩
    ⟨word_in (n := 16) (s12.word (o := 280) (by decide) (by decide) (L (v := a.ps.toNat) 4 rfl)) rfl, word_in (n := 16) (s12.word (o := 336) (by decide) (by decide) (L (v := a.config.toNat) 5 rfl)) rfl, word_in (n := 16) (s12.word (o := 256) (by decide) (by decide) (L (v := a.data.toNat) 3 rfl)) rfl, trivial⟩
    trivial trivial trivial trivial ⟨trivial, trivial⟩ (hz.trans hr2) ⟨fun z hl3 hz3 hK3 ↦ ?_, trivial⟩
  obtain ⟨k3, s3, -⟩ := hK3 (o := 8) (f' := openFrame) [(0, 8, 16)] (by decide +kernel) (Nat.add_comm _ _) (by decide +kernel) (frame_writes (by decide +kernel))
  have sz := s12.trans s3 fun b hb ↦ List.mem_filter.mpr ⟨hb, rfl⟩
  -- The blocks that stay.
  have hx : ∀ b ∈ [t] ++ termsBlocks st.data.dmem (ofr m0 5248) (openBasis a).terms.patterns.length (openBasis a).terms.rings.length, b ∈ own.filter (· ≠ (lp, 24 * lc)) := fun b hb ↦ by
    refine mf.mpr ⟨(List.mem_append.mp hb).elim (fun hb ↦ B.mid.held _ (List.mem_append_left _ hb)) fun hb ↦ (B.held (List.mem_append_left _ hb)).1, fun he ↦ hns.2.2 b hb _ List.mem_cons_self he⟩
  have he : Eqs st.data.dmem z.data.dmem (ofr m0 504) 136 := Eqs.ofFrame sz.frame (by decide +kernel) (by decide)
  obtain ⟨t1, t2⟩ := terms_move B.terms h.moved
  have t2' := t2 (openBasis a).terms.patterns.length (openBasis a).terms.rings.length
  obtain ⟨t3, t4⟩ := t1.keep he (sz.held.sub fun b hb ↦ hx b (List.mem_append_right _ (t2' ▸ hb)))
  have w480 := usizeAt_of_wordAt (sz.word (o := 480) (by decide) (by decide) (B.word (o := 480) (v := (openBasis a).a.size) List.mem_cons_self)) (B.word (o := 480) (v := (openBasis a).a.size) List.mem_cons_self).lt
  have w488 := usizeAt_of_wordAt (sz.word (o := 488) (by decide) (by decide) (B.word (o := 488) (v := t.1.toNat) (List.mem_of_getElem? (i := 1) rfl))) t.1.isLt
  have w496 := usizeAt_of_wordAt (sz.word (o := 496) (by decide) (by decide) (B.word (o := 496) (v := (openBasis a).a.size) (List.mem_of_getElem? (i := 2) rfl))) (B.word (o := 480) (v := (openBasis a).a.size) List.mem_cons_self).lt
  have hto := mf.mp (hx t (List.mem_append_left _ List.mem_cons_self))
  have hlt := own_live B.mid.kept hto.1
  rw [h.block.1] at hlt
  have hE : EsAt z.data.dmem t.1 (openBasis a).a.toList := Eqs.es (fun i hi ↦ sz.held t (mf.mpr hto) _ (inRange_lt' (by rw [Array.length_toList] at hi; rw [h.block.1]; exact hi))) h.table
  have hvb : vecBlock z.data.dmem (ofr m0 480) 24 = [t] := by
    rw [vecBlock_one w480 (p := t.1) (by rw [ofr_off]; exact w488) (by omega), ← h.block.1]
  have hbe : vecBlock z.data.dmem (ofr m0 480) 24 ++ termsBlocks z.data.dmem (ofr m0 504) (openBasis a).terms.patterns.length 1 = [t] ++ termsBlocks st.data.dmem (ofr m0 5248) (openBasis a).terms.patterns.length (openBasis a).terms.rings.length := by
    rw [hvb, ← t2', ← t4, hr1]
  refine .done _ ⟨hz3, hl3.2.2, σ2, own.filter (· ≠ (lp, 24 * lc)), ⟨?_, ⟨?_, by rw [ofr_off]; exact t3⟩, go_reg hl3 .rdi (.var 21) (by decide +kernel) rfl, (congrArg BitVec.toNat (go_reg hl3 .rsi (.var 18) (by decide +kernel) rfl)).trans (natW (by omega)), go_reg hl3 .rdx (.var 19) (by decide +kernel) rfl,
    go_reg hl3 .rcx (.ptr 0 488) (by decide +kernel) (Blocks.ofr_ptr 480), go_reg hl3 .r8 (.ptr 0 296) (by decide +kernel) (Blocks.ofr_ptr 288), go_reg hl3 .r9 (.var 22) (by decide +kernel) rfl⟩⟩
  · rw [hbe]
    refine B.mid.step k3 (sz.weaken (fun b hb ↦ ?_) (List.all_eq_true.mpr fun r hr ↦ by rw [Bool.or_eq_true]; exact .inr (List.any_eq_true.mpr ⟨r, hr, by simp⟩))) (by decide +kernel) (fun b hb hx' ↦ mf.mpr ⟨hb, fun he ↦ hx' ?_⟩) hx hns.1 (fun b hb ↦ .inl ?_)
      fun w hw ↦ by
        rw [List.mem_singleton.mp hw]
        exact go_word hrs2 hl3 0 (.var 20) (n := a.ps.toNat) (by decide +kernel) rfl
    · obtain ⟨y1, y2⟩ := List.mem_filter.mp hb
      exact mf.mpr ⟨y1, fun he ↦ of_decide_eq_true y2 (by rw [he]; exact List.mem_append_right _ (List.mem_append_right _ (by rw [hlb]; exact List.mem_cons_self)))⟩
    · rw [he]
      exact List.mem_append_right _ (List.mem_append_right _ (by rw [hlb]; exact List.mem_cons_self))
    · exact (List.mem_append.mp hb).elim (List.mem_append_left _) fun hb ↦ List.mem_append_right _ (List.mem_append_left _ hb)
  · exact ⟨t.1, ⟨_, w480, by rw [Array.length_toList], by omega⟩, by rw [ofr_off]; exact w488, by rw [ofr_off, Array.length_toList]; exact w496, hlt.2.2.1, h.block.2, by rw [Array.length_toList]; exact hlt.2.1, fun i hi ↦ esBytes_get hE.2 hi⟩

/-- **The arguments of the recursive prover**, from directive 3542 to 3574. -/
theorem args_made (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hfree : FreeSpec rt Sr) (hSr : Sr + (openFrame + 8) ≤ S) (hsz : 0 < (openBasis a).a.size) (h : AtTable rt S σ T pool wp tb cell sc a m0 σ' own st.data lines e pt pw ct cw t)
    (hpc : st.pc = Host.addrOf (k + 3542)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ z.pc = Host.addrOf (k + 3574) ∧ ∃ σ2 own2, AtRecArgs rt S σ T pool wp tb cell sc a m0 σ2 own2 z.data lines e pt pw ct cw) st :=
  (basis_moved E h hpc hr).bind fun _ ⟨r1, p1, h1⟩ ↦ args_loaded E hfree hSr hsz h1 p1 r1

end

#guard_axioms args_made

end ProverAsm.Whir.Open.Args
