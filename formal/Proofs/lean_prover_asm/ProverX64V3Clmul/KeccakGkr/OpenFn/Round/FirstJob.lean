module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.Round.FirstSlots
public import ProverX64V3Clmul.KeccakGkr.OpenFn.Round.NextJob
public import ProverX64V3Clmul.KeccakGkr.OpenFn.Round.FirstSite
public import ProverX64V3Clmul.KeccakGkr.RowsSums.Run12
public import ProverX64V3Clmul.KeccakGkr.RowsSums.Sources

/-!
# The dispatch of the first rows, run (x86-64)

- `firstE`, `firstSrc`: the dispatch's addresses and its row closure;
- `FirstEnd`: the state at its end (directive `1099`), the rows and the slots' sums made;
- `FirstHead.dispatch`: from the head (`965`) to there.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Statement.Bus (EsAt)
open ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Mle.EqEval (EAt)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.Prove (drive eq_add_of_inRange inRange_of_lt vecBlock pairBlock wordAt_of_natAt used_shared)
open ProverX64V3Clmul.KeccakGkr.OpenOpen (code jumpTargets)
open ProverX64V3Clmul.KeccakGkr.ProveLayer.Round (decNat nat64)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- The dispatch's addresses, the slots at `sl`. -/
def firstE (c : OCall) (P : StepPtrs) (sl : BitVec 64) : RsEnv := ⟨c.of 440, c.of 176, c.of 496, c.of 400, c.of 424, c.of 88, P.rwP, sl⟩

/-- Where the row closure's inputs are. -/
def firstA (c : OCall) (P : StepPtrs) : OpenAddrs := ⟨c.of 256, c.ca, c.of 680, c.ea, c.of 712, c.of 736, c.of 576, P.pkP, c.mv.eb.1, P.suP, c.mv.sb.1, 2 ^ c.P, c.n, c.n, c.n⟩

/-- **The closure that makes the first rows.** -/
def firstSrc (c : OCall) (P : StepPtrs) (gamma : E) : RowSrc := openSrc (firstA c P) c.n (firstIn c gamma)

/-- **After the dispatch that makes the first rows** (directive 1099): the rows and the slots' sums are the specification's. -/
structure FirstEnd [Kraken.Labels] (c : OCall) (lines : Nat → BitVec 64 × Nat) (P : StepPtrs) (gamma : E) (sp : Sponge) (pf : List UInt8) (pv : VecHdr) (σc : RtState) (sl : BitVec 64) (pe ef : Nat) (m : MachineData) : Prop where
  body : Body c lines ((sl, 128 * c.X.T) :: P.blocks c c.n) sp pf pv σc m
  rbx : reg m .rbx = sl
  r12 : reg m .r12 = BitVec.ofNat 64 c.X.T
  r13 : reg m .r13 = BitVec.ofNat 64 ef
  sum : pe + ef = c.X.T
  words : FWL c m (midW c P ++ slotW c sl pe)
  gammaAt : EsAt m.dmem (c.of 736) [gamma]
  done : RowsDone (firstE c P sl) (firstSrc c P gamma) c.X.T c.n m.dmem
  nz : P.rwP ≠ 0
  inputs : EsAt m.dmem P.inP c.inputsT.toList
  held : HeldAs c c.mv.taken m
  drive : drive Script.sampleE c.sp c.pf = some (gamma, sp, pf)

end

public section

theorem first_tab : (C12.tabL, spillBytes) ∈ proveImageAll.tables ∧ (C12.tabL, 16) ∈ proveImageAll.aligns := by decide +kernel

theorem firstFit [Kraken.Labels] {c : OCall} {vt1 : Label} (F : RowsFile c vt1 firstK.vt) : SiteFit firstK := ⟨⟨by decide, by decide⟩, by decide, by decide +kernel, F.vt2⟩

section
variable [Host] {k k1 S : Nat} {c : OCall} {lines : Nat → BitVec 64 × Nat} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {s st : MachineState} {P : StepPtrs} {gamma : E} {sl : BitVec 64} {pe ef : Nat} {vt1 : Label} {q : BitVec 64}

omit [Host] in
theorem toList_getD (a : Array E) (i : Nat) : a.toList.getD i 0 = a.getD i 0 := by simp [List.getD, Array.getD_eq_getD_getElem?]

omit [Host] in
/-- **A byte of the claims' objects** is one that the call only reads. -/
theorem RoB.of_clb [Kraken.Labels] (he : OEntry c) (hq : ClB c q) : RoB c q := by
  have hr := clb_rs hq
  have h := he.rsOff q hr
  exact ⟨he.rs_mapped hr, h.1, (he.clb_off hq).1, (he.clb_off hq).2, fun h' ↦ he.shared q (.inr (.inr (.inr (.inl hr)))) (used_shared h'), h.2.2.2.2.2⟩

omit [Host] in
/-- A block that the call moved in is as the call gave it. -/
theorem held_eat {m : MachineData} (h : HeldAs c c.mv.taken m) {b : Region} (hb : b ∈ c.mv.taken) {xs : List E} (hx : ProverAsm.Statement.SliceAt 24 8 (ProverAsm.Statement.F192At fun _ ↦ True) c.m0.dmem b.1.toNat xs) (hl : 24 * xs.length ≤ b.2) :
    NoWrap b.1 (24 * xs.length) ∧ ∀ i < xs.length, EAt m.dmem (b.1 + BitVec.ofNat 64 (24 * i)) (xs.getD i 0) := by
  obtain ⟨h1, h2⟩ := slice_at hx
  refine ⟨h1, fun i hi ↦ eAt_agree (h2 i hi) fun t ht ↦ ?_⟩
  rw [Prove.add_add_ofNat]
  exact h b hb _ (inRange_of_lt _ (by omega))

omit [Host] in
/-- **The instance's equality table and sums** are as the call gave them. -/
theorem moved_at [Kraken.Labels] (he : OEntry c) {m : MachineData} (h : HeldAs c c.mv.taken m) :
    (c.n ≤ c.mv.eb.2 ∧ NoWrap c.mv.eb.1 (24 * c.n) ∧ ∀ i < c.n, EAt m.dmem (c.mv.eb.1 + BitVec.ofNat 64 (24 * i)) (c.mv.eq.getD i 0)) ∧
      c.n ≤ c.mv.sb.2 ∧ NoWrap c.mv.sb.1 (48 * c.n) ∧ ∀ i < 2 * c.n, EAt m.dmem (c.mv.sb.1 + BitVec.ofNat 64 (24 * i)) (c.mv.ai.sums.getD i 0) := by
  have hsN : c.mv.ai.sums.toList.length = c.n * 2 := by rw [Array.length_toList]; exact he.facts.inst.size
  have heN : c.mv.eq.toList.length = c.n := by rw [Array.length_toList]; exact he.facts.eq
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, v0, vc, v1, v2, vd, v3, -⟩ := he.pre
  obtain ⟨_, eqq, ecw, eqw, -, eqc, _, eqs⟩ := v0
  obtain ⟨_, suq, scw, suw, -, -, suc, _, sus⟩ := v2
  have heq : eqq = c.mv.eb.1.toNat := (wordAt_of_natAt eqw).2.symm.trans v1.2
  have hsq : suq = c.mv.sb.1.toNat := (wordAt_of_natAt suw).2.symm.trans v3.2
  subst heq hsq
  have ecap : c.n ≤ c.mv.eb.2 := by rw [← vc.2, (wordAt_of_natAt ecw).2, ← heN]; exact eqc
  have scap : c.n ≤ c.mv.sb.2 := by rw [← vd.2, (wordAt_of_natAt scw).2]; omega
  obtain ⟨en, ee⟩ := held_eat h (b := vecBlock c.mv.eb) (by simp [Prove.OpenMoved.taken]) (xs := c.mv.eq.toList) eqs (by rw [heN]; show 24 * c.n ≤ 24 * c.mv.eb.2; omega)
  obtain ⟨sn, se⟩ := held_eat h (b := pairBlock c.mv.sb) (by simp [Prove.OpenMoved.taken]) (xs := c.mv.ai.sums.toList) sus (by rw [hsN]; show 24 * (c.n * 2) ≤ 48 * c.mv.sb.2; omega)
  rw [heN] at en ee
  rw [hsN] at sn se
  have sn' : NoWrap c.mv.sb.1 (24 * (c.n * 2)) := sn
  refine ⟨⟨ecap, en, fun i hi ↦ ?_⟩, scap, ?_, fun i hi ↦ ?_⟩
  · have := ee i hi; rwa [toList_getD] at this
  · unfold NoWrap at sn' ⊢; omega
  · have := se i (by omega); rwa [toList_getD] at this

omit [Host] in
/-- The claim's bytes that the closure reads. -/
theorem clb_mu (c : OCall) : (∀ q, InRange (c.ca + 72#64) (24 * 16) q → ClB c q) ∧ ∀ q, InRange (c.ea + 8#64) 16 q → ClB c q := by
  refine ⟨fun q hq ↦ ⟨(c.ca, 456), by simp, ?_⟩, fun q hq ↦ ⟨(c.ea, 24), by simp, ?_⟩⟩ <;> obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
  · rw [show (72#64 : BitVec 64) = BitVec.ofNat 64 72 from rfl, Prove.add_add_ofNat]
    exact inRange_of_lt _ (by omega)
  · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, Prove.add_add_ofNat]
    exact inRange_of_lt _ (by omega)

/-- **What the row closure reads, at the head.** -/
theorem FirstHead.src (he : OEntry c) (H : FirstHead c lines P gamma sp pf pv σ sl pe ef st.data) : (firstSrc c P gamma).Inv st.data.dmem := by
  have R := H.body.run
  have hn16 : c.n = 16 * 2 ^ c.P := by show 2 ^ (c.P + 4) = _; rw [Nat.pow_add, Nat.mul_comm]
  have hn56 : c.n < 2 ^ 56 := Nat.pow_lt_pow_right (by decide) (nv_small he)
  obtain ⟨⟨-, en, ee⟩, -, sn, se⟩ := moved_at he H.held
  obtain ⟨-, -, -, -, -, -, -, mul, mus⟩ := he.claimAt
  obtain ⟨mn, mue⟩ := slice_at mus
  rw [mul] at mn mue
  have e64 : ∀ {n : Nat}, n < 2 ^ 64 → (BitVec.ofNat 64 n).toNat = n := fun h ↦ nat64 h
  have mpk : (P.pkP, 24 * 2 ^ c.P) ∈ (sl, 128 * c.X.T) :: P.blocks c c.n := by simp [StepPtrs.blocks]
  have msu : (P.suP, 24 * c.n) ∈ (sl, 128 * c.X.T) :: P.blocks c c.n := by simp [StepPtrs.blocks]
  have c1 : WordsAt st.data.dmem (c.of 256) 6 fun j ↦ [c.ca, c.of 680, c.ea, c.of 712, c.of 736, c.of 576].getD j 0 := fun j hj ↦ by
    rw [of_add]
    interval_cases j
    · exact H.words.nth 28 rfl
    · exact H.words.nth 29 rfl
    · exact H.words.nth 30 rfl
    · exact H.words.nth 31 rfl
    · exact H.words.nth 32 rfl
    · exact H.words.nth 33 rfl
  have c2 : WordsAt st.data.dmem (c.of 680 + 8#64) 2 fun j ↦ [P.pkP, BitVec.ofNat 64 (2 ^ c.P)].getD j 0 := by
    rw [show c.of 680 + 8#64 = c.of 688 from of_add c 680 8]
    exact words2 (H.words.nth 23 rfl) (by rw [e64 (by omega)]; exact H.words.nth 24 rfl)
  have c3 : WordsAt st.data.dmem (c.ea + 8#64) 2 fun j ↦ [c.mv.eb.1, BitVec.ofNat 64 c.n].getD j 0 := fun j hj ↦ by
    have rd : ∀ {o v : Nat}, o + 8 ≤ 24 → WordAt c.m0.dmem (c.ea + BitVec.ofNat 64 o) 8 v → WordAt st.data.dmem (c.ea + BitVec.ofNat 64 o) 8 v := fun {o v} ho h ↦ h.of_agree fun i hi ↦ by
      rw [Prove.add_add_ofNat]; exact R.claim_get he ⟨(c.ea, 24), by simp, inRange_of_lt _ (by omega)⟩
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, ⟨_, _, -, -, eqn, -⟩, -, v1, -⟩ := he.pre
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, Prove.add_add_ofNat]
    interval_cases j
    · exact rd (by decide) v1
    · show WordAt _ _ 8 (BitVec.ofNat 64 c.n).toNat
      rw [e64 (by omega), ← show c.mv.eq.toList.length = c.n by rw [Array.length_toList]; exact he.facts.eq]
      exact rd (by decide) (wordAt_of_natAt eqn)
  have c4 : WordsAt st.data.dmem (c.of 712 + 8#64) 2 fun j ↦ [P.suP, BitVec.ofNat 64 c.n].getD j 0 := by
    rw [show c.of 712 + 8#64 = c.of 720 from of_add c 712 8]
    exact words2 (H.words.nth 13 rfl) (by rw [e64 (by omega)]; exact H.words.nth 14 rfl)
  have c5 : WordsAt st.data.dmem (c.of 576 + 8#64) 2 fun j ↦ [c.mv.sb.1, BitVec.ofNat 64 c.n].getD j 0 := by
    rw [show c.of 576 + 8#64 = c.of 584 from of_add c 576 8]
    exact words2 (H.words.nth 20 rfl) (by rw [e64 (by omega)]; exact H.words.nth 21 rfl)
  have c6 : F192sAt st.data.dmem (c.ca + 72#64) 16 (firstIn c gamma).mu := f192s_eat (x := fun j ↦ c.cl.mu.getD j 0) fun j hj ↦ eAt_agree (mue j hj) fun t ht ↦ by
    rw [Prove.add_add_ofNat]
    exact R.claim_get he ((clb_mu c).1 _ (inRange_of_lt _ (by omega)))
  have c7 : F192sAt st.data.dmem P.pkP (2 ^ c.P) (firstIn c gamma).pack := f192s_eat (x := fun j ↦ c.pack.getD j 0) fun j hj ↦ H.packAt j hj
  have c8 : F192sAt st.data.dmem c.mv.eb.1 c.n (firstIn c gamma).eq := f192s_eat (x := fun j ↦ c.mv.eq.getD j 0) fun j hj ↦ ee j hj
  have c9 : F192sAt st.data.dmem P.suP c.n (firstIn c gamma).inputSums := f192s_of H.sumsAt (by rw [inSums_len]) fun j hj ↦ by rw [toList_getD]; rfl
  have c10 : F192sAt st.data.dmem c.mv.sb.1 (2 * c.n) fun j ↦ (firstIn c gamma).sums (j / 2) (if j % 2 = 0 then 0 else 1) := fun j hj i hi ↦ by
    have e : lE (c.mv.ai.sums.getD j 0) = (firstIn c gamma).sums (j / 2) (if j % 2 = 0 then 0 else 1) := by
      show _ = lE (c.mv.ai.sums.getD (2 * (j / 2) + (if j % 2 = 0 then (0 : Fin 2) else 1).val) 0)
      have : 2 * (j / 2) + (if j % 2 = 0 then (0 : Fin 2) else 1).val = j := by split <;> simp <;> omega
      rw [this]
    exact (f192s_eat (x := fun j ↦ c.mv.ai.sums.getD j 0) se j hj i hi).trans (congrArg (fun x ↦ some (f192Byte x i)) e)
  have c11 : F192sAt st.data.dmem (c.of 736) 1 fun _ ↦ lE gamma := f192s_of H.gammaAt (by simp) fun j hj ↦ by
    obtain rfl : j = 0 := by omega
    rfl
  exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, Nat.le_of_eq hn16, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, of_noWrap he (by decide) (by decide), mn, of_noWrap he (by decide) (by decide), (he.rsOk (c.ea, 24) (by simp [OCall.objs])).1,
    of_noWrap he (by decide) (by decide), of_noWrap he (by decide) (by decide), of_noWrap he (by decide) (by decide), (R.block_reg he mpk).2.2.1, en, (R.block_reg he msu).2.2.1, sn⟩

/-- The blocks that the row closure reads. -/
abbrev firstBs (c : OCall) (P : StepPtrs) : List Region := [(P.suP, 24 * c.n), (P.pkP, 24 * 2 ^ c.P), vecBlock c.mv.eb, pairBlock c.mv.sb]

omit [Host] in
/-- **Where the bytes are that the row closure reads.** -/
theorem first_rd [Kraken.Labels] (he : OEntry c) (h1 : c.n ≤ c.mv.eb.2) (h2 : c.n ≤ c.mv.sb.2) (h : (firstSrc c P gamma).Rd q) : RdAt firstK c (firstBs c P) q := by
  have wrd : ∀ {o n : Nat}, okSite firstK o n = true → InRange (c.of o) n q → RdAt firstK c (firstBs c P) q := fun h hq ↦ .inl ⟨_, _, h, hq⟩
  rcases h with h | h | h | h | h | h | h | h | h | h | h
  · exact wrd (o := 256) (by decide) h
  · exact .inr (.inr (.of_clb he ((clb_mu c).1 _ h)))
  · exact wrd (o := 688) (n := 16) (by decide) (by rw [← of_add c 680 8]; exact h)
  · exact .inr (.inr (.of_clb he ((clb_mu c).2 _ h)))
  · exact wrd (o := 720) (n := 16) (by decide) (by rw [← of_add c 712 8]; exact h)
  · exact wrd (o := 584) (n := 16) (by decide) (by rw [← of_add c 576 8]; exact h)
  · exact wrd (o := 736) (by decide) h
  · exact .inr (.inl ⟨(P.pkP, 24 * 2 ^ c.P), by simp, h⟩)
  · exact .inr (.inl ⟨vecBlock c.mv.eb, by simp, Nat.lt_of_lt_of_le h (by show 24 * c.n ≤ 24 * c.mv.eb.2; omega)⟩)
  · exact .inr (.inl ⟨(P.suP, 24 * c.n), by simp, h⟩)
  · exact .inr (.inl ⟨pairBlock c.mv.sb, by simp, Nat.lt_of_lt_of_le h (by show 48 * c.n ≤ 48 * c.mv.sb.2; omega)⟩)

/-- The rows and the slots are none of the blocks that the closure reads. -/
theorem first_ne {bl : List Region} {m : MachineData} (he : OEntry c) (hbl : bl = (sl, 128 * c.X.T) :: P.blocks c c.n) (R : ORun c lines bl sp pf pv σ m) :
    (∀ b ∈ firstBs c P, b ∈ bl) ∧ (P.rwP, 96 * c.n) ∉ firstBs c P ∧ (sl, 128 * c.X.T) ∉ firstBs c P ∧ (P.rwP, 96 * c.n) ≠ (sl, 128 * c.X.T) := by
  have hbA := R.blApart
  simp only [hbl, StepPtrs.blocks, Prove.OpenMoved.taken, List.pairwise_cons] at hbA
  obtain ⟨a0, a1, a2, a3, a4, a5, -⟩ := hbA
  have m0 : (sl, 128 * c.X.T) ∈ bl := by rw [hbl]; exact List.mem_cons_self ..
  have mrw : (P.rwP, 96 * c.n) ∈ bl := by simp [hbl, StepPtrs.blocks]
  have hM : ∀ b ∈ firstBs c P, b ∈ bl := fun b hb ↦ by
    simp only [firstBs, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> simp [hbl, StepPtrs.blocks, Prove.OpenMoved.taken]
  refine ⟨hM, fun hb ↦ ?_, fun hb ↦ ?_, (R.blk_ne he (a := (sl, 128 * c.X.T)) (b := (P.rwP, 96 * c.n)) (a0 _ (by simp)) m0).symm⟩ <;>
    simp only [firstBs, List.mem_cons, List.not_mem_nil, or_false] at hb <;> rcases hb with h | h | h | h
  · exact R.blk_ne he (a := (P.suP, 24 * c.n)) (b := (P.rwP, 96 * c.n)) (a2 _ (by simp)) (hM _ (by simp [firstBs])) h.symm
  · exact R.blk_ne he (a := (P.pkP, 24 * 2 ^ c.P)) (b := (P.rwP, 96 * c.n)) (a3 _ (by simp)) (hM _ (by simp [firstBs])) h.symm
  · exact R.blk_ne he (a5 _ (by simp)) mrw h
  · exact R.blk_ne he (a5 _ (by simp)) mrw h
  all_goals exact R.blk_ne he (a0 _ (by simp)) m0 h

/-- **The job's invariant at the head.** -/
theorem FirstHead.inv (he : OEntry c) (F : RowsFile c vt1 firstK.vt) (H : FirstHead c lines P gamma sp pf pv σ sl pe ef st.data) :
    RsInv (firstE c P sl) (firstSrc c P gamma) C12.tabL c.X.T c.n st.data.dmem ∧ ∀ q, RsRd (firstE c P sl) (firstSrc c P gamma) C12.tabL q → SiteG firstK c ((sl, 128 * c.X.T) :: P.blocks c c.n) q := by
  obtain ⟨⟨h1, -⟩, h2, -⟩ := moved_at he H.held
  obtain ⟨n1, n2, n3, n4⟩ := first_ne he rfl H.body.run
  have w1 : FW c st.data 440 (c.of 176).toNat ∧ FW c st.data (440 + 8) (c.of 496).toNat := ⟨H.words.nth 51 rfl, H.words.nth 52 rfl⟩
  have w2 : FW c st.data 176 sl.toNat ∧ FW c st.data (176 + 8) 1 ∧ FW c st.data (176 + 16) c.X.T := ⟨H.words.nth 48 rfl, H.words.nth 49 rfl, H.words.nth 50 rfl⟩
  have w3 : FW c st.data (496 + 16) (c.of 400).toNat := H.words.nth 41 rfl
  have w4 : FW c st.data 400 (c.of 424).toNat ∧ FW c st.data (400 + 8) (c.of 88).toNat := ⟨H.words.nth 38 rfl, H.words.nth 39 rfl⟩
  have w5 : FW c st.data 424 (c.of 256).toNat := H.words.nth 40 rfl
  have w6 : FW c st.data 88 P.rwP.toNat ∧ FW c st.data (88 + 8) 1024 ∧ FW c st.data (88 + 16) c.n := ⟨H.words.nth 35 rfl, H.words.nth 36 rfl, H.words.nth 37 rfl⟩
  exact rows_inv (K := firstK) (bs := firstBs c P) he F H.body.run first_tab.1 first_tab.2 (by decide) w1 w2 w3 w4 w5 w6 (H.src he) (fun _ h ↦ first_rd he h1 h2 h) n1 (by simp [StepPtrs.blocks]) (List.mem_cons_self ..) n2 n3 n4

/-- **The site's conditions at the head.** -/
theorem FirstHead.at (he : OEntry c) (F : RowsFile c vt1 firstK.vt) (H : FirstHead c lines P gamma sp pf pv σ sl pe ef st.data) (hpc : st.pc = Host.addrOf (k + 965)) : AtHeadK firstK k c.dc σ lines (tasks c.n) st := by
  have R := H.body.run
  have hnv := nv_small he
  have hn56 : c.n < 2 ^ 56 := Nat.pow_lt_pow_right (by decide) hnv
  have raw : ∀ {o v : Nat}, FW c st.data o v → WordAt st.data.dmem (c.l + BitVec.ofNat 64 (o + 16)) 8 v := fun h ↦ by rwa [FW, of_eq] at h
  have l560 : (Sym.load 0 560 8).eval (firstK.headEnv c.dc st.data) = BitVec.ofNat 64 c.n := ProverX64V3Clmul.Trace.eval_load (env := firstK.headEnv c.dc st.data) (r := 0) (raw (H.words.nth 8 rfl))
  exact
    { pc := hpc
      rsp := H.body.rsp.trans (of_eq c 0)
      it := H.r15
      cnt := by
        show BinOp.apply .shr .W64 ((Sym.load 0 560 8).eval _ + BitVec.ofNat 64 1023) (BitVec.ofNat 64 10) = _
        rw [l560, ← BitVec.ofNat_add, ProverX64V3Clmul.Trace.shr_apply (by omega) 10 (by decide)]
        rfl
      nLt := by unfold tasks rowChunk; omega
      inv := R.headInv (firstFit F) he F.free
      df := H.body.df
      regs := fun p hp ↦ by
        rw [List.mem_singleton.mp hp]
        exact H.r12.trans (congrArg (BitVec.ofNat 64) (raw (H.words.nth 45 rfl)).2).symm
      itW := .inr (.inr (.inl (raw (H.words.nth 5 rfl))))
      zt := .inl rfl
      nt := fun b hb ↦ by
        cases hb
        show CmpOp.apply .ult .W32 (reg st.data .rbp) (BitVec.ofNat 64 11) = _
        rw [H.rbp]
        have hP : c.P + 4 = c.nv := rfl
        have h5 := he.facts.steps
        have e : c.n = 2 ^ c.nv := rfl
        rw [e]
        generalize c.nv = v at *
        interval_cases v <;> first | omega | decide }

/-- **The dispatch that makes the first rows.** -/
theorem FirstHead.dispatch (hp : Placed openCode k) (h1 : Placed ProverX64V3Clmul.KeccakGkr.OpenRowsAndSumsClosure12.code k1) (he : OEntry c) (F : RowsFile c vt1 firstK.vt) (L : SiteLib c S) (hS : c.rt.budget + C12.fsz ≤ S)
    (H : FirstHead c lines P gamma sp pf pv σ sl pe ef st.data) (hpc : st.pc = Host.addrOf (k + 965)) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + 1099) ∧ ∃ lines' σ', FirstEnd c lines' P gamma sp pf pv σ' sl pe ef s.data) st := by
  have R := H.body.run
  have hh : 0 < c.n := Nat.two_pow_pos _
  obtain ⟨hI, hRd⟩ := H.inv he F
  set bl := (sl, 128 * c.X.T) :: P.blocks c c.n with hbl
  have m1 : (sl, 128 * c.X.T) ∈ bl := List.mem_cons_self ..
  have m2 : (P.rwP, 96 * c.n) ∈ bl := by simp [hbl, StepPtrs.blocks]
  have hrw : 0 < (firstE c P sl).rowsP.toNat := by
    by_contra h
    exact H.nz (BitVec.eq_of_toNat_eq (Nat.eq_zero_of_not_pos h))
  have hloc : (firstSrc c P gamma).Local := openSrc_local ..
  have hent : Kraken.label! firstK.tramp = Host.addrOf k1 := h1.label (j := 0) (by decide +kernel)
  have hrun : RowsRun c.rt S c.X.T c.X.tbs (Host.addrOf k1) C12.tabL (firstE c P sl) (firstSrc c P gamma) c.n (addrOf firstK.vt) c.X.cell fun _ ↦ False := C12.rows_run h1 hS hloc hrw
  have J := rows_job (K := firstK) (bl := bl) (d0 := st.data) hrun hloc hI hrw hh (by show (⟨_, _, _, _⟩ : Job) = ⟨_, _, _, _⟩; rw [hent]; exact congrArg (fun a ↦ (⟨a, _, _, _⟩ : Job)) (of_eq c 440).symm) hRd m2 m1
  refine (job_run firstKit hp he (firstFit F) L R (H.at he F hpc) J).mono fun s hs ↦ ?_
  obtain ⟨σ', lines', cs, D⟩ := hs.resolve_left fun ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil
  have hBf : ∀ q, rowsBf (firstE c P sl) c.X.T c.n q → Ours c bl q := fun q hq ↦ .inr (hq.elim (fun h ↦ ⟨_, m2, h⟩) fun h ↦ ⟨_, m1, h⟩)
  obtain ⟨R', K⟩ := D.run he (firstFit F) F.free R (H.body.rsp.trans (of_eq c 0)) H.body.df hBf fun w _ ↦ ⟨fun _ h ↦ absurd h List.not_mem_nil, .nil⟩
  have hsl : slotsB (rowsW (firstE c P sl) (firstSrc c P gamma) c.X.T c.n st.data.dmem) c.X.T s.data.dmem = [] := List.flatMap_eq_nil_iff.mpr fun _ _ ↦ rfl
  rw [hsl, List.nil_append] at R'
  have hsh : ∀ q, LineB c lines q ∨ c.X.W lines st.data.dmem q → c.X.Shared lines st.data.dmem q := fun q hq ↦ hq.elim (fun hq ↦ .inl (.inr (.inr hq))) fun hq ↦ .inl hq
  have hbA := R.blApart
  simp only [hbl, StepPtrs.blocks, List.pairwise_cons] at hbA
  obtain ⟨a0, a1, a2, a3, a4, a5, -⟩ := hbA
  have inB : ∀ b ∈ (P.inP, 98304) :: c.mv.taken, b ∈ bl := fun b hb ↦ by
    rcases List.mem_cons.mp hb with rfl | hb
    · simp [hbl, StepPtrs.blocks]
    · simp [hbl, StepPtrs.blocks, hb]
  have a0' : ∀ b ∈ (P.inP, 98304) :: c.mv.taken, Apart sl (128 * c.X.T) b.1 b.2 := fun b hb ↦ a0 b (by
    rcases List.mem_cons.mp hb with rfl | hb
    · simp
    · simp [hb])
  have arw : ∀ b ∈ (P.inP, 98304) :: c.mv.taken, Apart P.rwP (96 * c.n) b.1 b.2 := fun b hb ↦ by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact (a1 (P.rwP, 96 * c.n) (by simp)).symm
    · exact a5 b hb
  have Y : Stay c ((P.inP, 98304) :: c.mv.taken) (siteDr firstK) st.data.dmem s.data.dmem := stay_of he R K (fun _ h ↦ h) inB fun b hb q hq ↦ by
    have ho := (R.blOff b (inB b hb) q hq).1
    have hw := (R.block_reg he (inB b hb)).2.2.1
    refine ⟨fun h ↦ ho (hsh q (.inl h)), fun h ↦ h.elim (fun h ↦ ho (hsh q (.inr h))) fun h ↦ h.elim (fun h ↦ ?_) fun h ↦ ?_⟩
    · exact ProverX64V3Clmul.Runtime.not_inRange_of_apart (arw b hb) (R.block_reg he m2).2.2.1 hw hq h
    · exact ProverX64V3Clmul.Runtime.not_inRange_of_apart (a0' b hb) (R.block_reg he m1).2.2.1 hw hq h
  have hsv := saved_keep he R H.body.saved K fun q hq ↦ by
    rcases hq with hq | hq | hq
    · exact fun h ↦ R.stackX q (.inl h) (hsh q (.inl hq))
    · exact fun h ↦ R.stackX q (.inl h) (hsh q (.inr hq))
    · exact ours_stk he R (hBf q hq)
  have wT : (DVal.word 80).eval c.dc st.data = BitVec.ofNat 64 c.X.T := by
    have h := H.words.nth 45 rfl
    simp only [FW] at h; rw [of_eq] at h
    exact congrArg (BitVec.ofNat 64) h.2
  refine ⟨D.pc, lines', σ', ?_⟩
  exact
    { body := ⟨D.site.rsp.trans (of_eq c 0).symm, D.site.df, hsv, R'⟩
      rbx := (D.regs (.rbx, .kept .rbx) (by simp [firstK])).trans H.rbx
      r12 := (D.regs (.r12, .word 80) (by simp [firstK])).trans wT
      r13 := (D.regs (.r13, .kept .r13) (by simp [firstK])).trans H.r13
      sum := H.sum
      words := H.words.keep Y rfl
      gammaAt := Y.es rfl H.gammaAt
      done := rows_done hI hrw (fun w hw ↦ H.zero w hw) D
      nz := H.nz
      inputs := Y.blk (b := (P.inP, 98304)) (by simp) (by rw [inputsT_cnt]) H.inputs
      held := Y.held (fun _ h ↦ List.mem_cons_of_mem _ h) H.held
      drive := H.drive }

end

end

#guard_axioms FirstHead.dispatch

end ProverX64V3Clmul.KeccakGkr.OpenFn
