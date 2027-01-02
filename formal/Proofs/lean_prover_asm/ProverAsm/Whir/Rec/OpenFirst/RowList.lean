module

public import ProverAsm.Whir.Rec.OpenFirst.Once
public import ProverAsm.Whir.Rec.OpenFirst.RowLoop
public import ProverAsm.Whir.Rec.OpenFirst.RowHead
import ProverAsm.Whir.Rec.OpenFirst.FillModel
import ProverAsm.Commit.X64.Finish.Nodes
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# The openings of level 0: the rows of the opened leaves are listed (x86-64)

- `rowK`: the row of a leaf as the opening has it, the lanes of the stack. `ListAt`: the cut at directive 3977, where a list has each opened leaf's row in a block of its own.
- `rows_listed`: from directive 3754 (`OnceAt`) to 3977, or a block was refused.
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit
open ProverAsm.Whir.Rec.OpenFirst.Order (sortedOnce)
open ProverAsm.Model.Merkle (flatStart)
open ProverAsm.Whir.Rec.Rounds (toNat64)
open ProverX64V3Clmul.Whir.Open ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverX64V3Clmul.KeccakGkr.RowsSums

set_option linter.unusedSectionVars false

@[expose] public section

/-- The row of leaf `q` as the opening has it: the lanes of the stack, without the zero words before them. -/
def rowK (a : RecArgs) (q : Nat) : List K :=
  (List.range a.nLanes).map fun j ↦ codewordAt (dom a) a.ρ (laneMsg a.stack a.nLanes (rowWordsOf a.nLanes) (2 ^ (a.μ - 6))) q (rowWordsOf a.nLanes - a.nLanes + j)

/-- **A token in the list at `tp`**: entry `t` is a `Vec<u8>` of `c` bytes with the capacity `c`, its block `b`. -/
def TokAt (d : DataMem) (tp : BitVec 64) (t : Nat) (b : BitVec 64) (xs : List UInt8) : Prop :=
  ProverAsm.Runtime.WordAt d (tp + BitVec.ofNat 64 (24 * t)) 8 xs.length ∧ ProverAsm.Runtime.WordAt d (tp + BitVec.ofNat 64 (24 * t + 8)) 8 b.toNat ∧ ProverAsm.Runtime.WordAt d (tp + BitVec.ofNat 64 (24 * t + 16)) 8 xs.length ∧ BytesAt d b xs

/-- **Directive 3977, block `_626`: the rows are listed.** The list is in the block `tp`, of capacity the number of the opened leaves, and row `t` in the block `bs t`. R8 and R10 are their number, RBP the leaves, RBX the
codeword's tag. -/
structure ListAt [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp' tb cell : BitVec 64) (sc : Scratches) (a : RecArgs) (m0 mQ : MachineData) (own : List (BitVec 64 × Nat))
    (qs : List Nat) (v2 : Nat) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (gp rp vp wp lp sp tp : BitVec 64) (bs : Nat → BitVec 64) (gc rc wc : Nat) (m : MachineData) : Prop where
  since : Since rt S σ T pool wp' tb cell sc a m0 mQ own
    (news (8 * a.nLanes) bs (sortedOnce qs).length ++ (tp, 24 * (sortedOnce qs).length) :: (sp, 8 * qs.length) :: (localBs a qs lp ++ openBs qs wp vp rp gp wc rc gc)) recFrame σ' lines m
  stay : Stay a m0 qs v2 gp rp vp gc rc m
  groups : GroupVec a m0 qs wp wc m
  n : FrWord m0 440 (leaves a qs).length m
  nodesPtr : FrWord m0 168 lp.toNat m
  nodesLen : FrWord m0 120 (flatStart (leaves a qs).length (cutOf (dom a))) m
  nodes : LocalAt a qs lp m.dmem
  size : FrWord m0 520 (2 ^ dom a) m
  list : UsizesAt m.dmem sp (sortedOnce qs)
  cap : FrWord m0 3136 (sortedOnce qs).length m
  ptr : FrWord m0 3144 tp.toNat m
  toks : ∀ t (h : t < (sortedOnce qs).length), TokAt m.dmem tp t (bs t) ((rowK a (sortedOnce qs)[t]).flatMap K.toBytes)
  rbp : reg m .rbp = sp
  r10 : reg m .r10 = BitVec.ofNat 64 (sortedOnce qs).length
  r8 : reg m .r8 = BitVec.ofNat 64 (sortedOnce qs).length
  rbx : FrWord m0 72 (reg m .rbx).toNat m

end

public section

theorem once_mem {qs : List Nat} {q : Nat} : q ∈ sortedOnce qs ↔ q ∈ qs := by
  unfold sortedOnce
  rw [ProverAsm.Model.Merkle.mem_dedupAdjacent, List.mem_mergeSort]

theorem once_pairwise (qs : List Nat) : (sortedOnce qs).Pairwise (· < ·) := ProverAsm.Model.Merkle.dedupAdjacent_sorted (ProverAsm.Model.Merkle.sorted_mergeSort qs)

theorem once_few (qs : List Nat) : (sortedOnce qs).length ≤ qs.length :=
  have h1 : (sortedOnce qs).Nodup := (once_pairwise qs).imp fun h ↦ Nat.ne_of_lt h
  (h1.subperm fun _ h ↦ once_mem.mp h).length_le

theorem once_some {qs : List Nat} (h : qs ≠ []) : 0 < (sortedOnce qs).length := by
  obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ h
  exact List.length_pos_of_mem (once_mem.mpr hq)

/-- **Words from their numbers.** -/
theorem ks_of_has {d : MachineData} : ∀ {xs : List K} {p : BitVec 64}, Has xs.length (fun j ↦ (xs.getD j 0).lane.toNat) p d → Mapped d.dmem p (8 * xs.length) → BytesAt d.dmem p (xs.flatMap K.toBytes)
  | [], _, _, _ => fun _ hi ↦ absurd hi (Nat.not_lt_zero _)
  | x :: xs, p, h, hm => by
    have hl : 8 * (x :: xs).length = 8 * xs.length + 8 := by rw [List.length_cons, Nat.mul_succ]
    have h0 := h 0 (by simp)
    rw [show p + BitVec.ofNat 64 (8 * 0) = p from BitVec.add_zero p] at h0
    rw [List.flatMap_cons]
    refine ProverAsm.Commit.X64.Finish.bytesAt_append (k_bytes (fun i hi ↦ hm i (by omega)) h0) ?_
    rw [k_len]
    refine ks_of_has (fun j hj ↦ ?_) fun i hi ↦ ?_
    · have := h (j + 1) (by simpa using hj)
      rw [shift, show 8 + 8 * j = 8 * (j + 1) by omega, this]
      rfl
    · rw [shift]
      exact hm _ (by omega)

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ1 : RtState} {T : Nat} {pool wp' tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 mQ : MachineData} {own : List (BitVec 64 × Nat)} {k : Nat} {qs : List Nat} {v2 gc rc wc qc : Nat} {qp gp rp vp wp lp sp : BitVec 64} {lines : Nat → BitVec 64 × Nat} {s0 st : MachineState}

/-- The local tree's nodes in a later state that leaves their block. -/
theorem LocalAt.keep {m m' : MachineData} {R : List (BitVec 64 × Nat)} (h : LocalAt a qs lp m.dmem) (hq : qs ≠ []) (hs : OwnSame R m.dmem m'.dmem)
    (hb : cutOf (dom a) ≠ 0 → (lp, 32 * flatStart (leaves a qs).length (cutOf (dom a))) ∈ R) : LocalAt a qs lp m'.dmem := fun l hl i hi ↦ by
  obtain ⟨v, hv, hx⟩ := h l hl i hi
  refine ⟨v, hv, fun t ht ↦ ?_⟩
  rw [← hx t ht]
  have hc0 : cutOf (dom a) ≠ 0 := by omega
  have ht' : t < 32 := by rwa [NativeProver.Transcript.length_digestBytes] at ht
  have hc4 : cutOf (dom a) = 4 := ((cut_cases a).resolve_left fun h ↦ hc0 h.1).1
  have hg := groups_pos (a := a) hq
  have hfl := climb_before (n := (leaves a qs).length) (g := (groupsOf a qs).length) (l := l) (t := 3) (by rw [leaves_length, hc4]; omega) (by omega) (by decide)
  rw [show 3 + 1 = cutOf (dom a) from hc4.symm] at hfl
  refine hs _ (hb hc0) _ ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_lt' (by omega)

/-- The row's bytes, from the loop's numbers. -/
theorem row_bytes {m : MachineData} {b : BitVec 64} {s q : Nat} (hs : s < (leaves a qs).length) (hq : (leaves a qs)[s] = q) (hn : a.nLanes ≤ rowWordsOf a.nLanes) {idx : Nat → Nat} {t : Nat} (ht : idx t = s)
    (h : Has a.nLanes (fun j ↦ ((groupWords a qs).getD (laneStart (rowWordsOf a.nLanes) a.nLanes idx t + j) 0).lane.toNat) b m) (hm : Mapped m.dmem b (8 * a.nLanes)) : BytesAt m.dmem b ((rowK a q).flatMap K.toBytes) := by
  have hl : (rowK a q).length = a.nLanes := by simp [rowK]
  refine ks_of_has (fun j hj ↦ ?_) (by rw [hl]; exact hm)
  rw [hl] at hj
  rw [h j hj]
  show ((groupWords a qs).getD (laneStart _ _ idx t + j) 0).lane.toNat = _
  unfold laneStart
  rw [ht, Nat.add_assoc, groupWords_at hs (by omega), hq]
  show _ = ((rowK a q).getD j 0).lane.toNat
  rw [List.getD_eq_getElem _ _ (by rw [hl]; exact hj)]
  simp [rowK]

set_option maxHeartbeats 1000000 in
/-- **The rows of the opened leaves are listed.** -/
theorem rows_listed (hp : Placed recCode k) (halloc : RustAllocSpec rt Sr) (hSr0 : Sr + (recFrame + 16) ≤ S) (hE : RecEntry rt S σ T pool wp' tb cell sc a W m0) (hI : RecImage S σ T pool wp' tb cell sc a m0) (htb : sc.tbs 0 = tb)
    (hC : OpenCx a m0 mQ own qp qc qs) (h : OnceAt rt S σ T pool wp' tb cell sc a m0 mQ own qs v2 σ1 lines gp rp vp wp lp sp gc rc wc st.data) (hpc : st.pc = Host.addrOf (k + 3754)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (Reaches s0 st' ∧ st'.pc = Host.addrOf (k + 3977) ∧ ∃ σ' tp bs, ListAt rt S σ T pool wp' tb cell sc a m0 mQ own qs v2 σ' lines gp rp vp wp lp sp tp bs gc rc wc st'.data) ∨
      StageStop (recStage k) s0 st') st := by
  have hfr : recFrame = 7816 := rfl
  have hS8 : recFrame + 8 ≤ S := by omega
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := dom_facts hE
  obtain ⟨j, hj1, hj8, hj, hjn⟩ := row_bounds d4 d5
  obtain ⟨own1, hown1⟩ : ∃ o, o = (localBs a qs lp ++ openBs qs wp vp rp gp wc rc gc) ++ own := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = (sortedOnce qs).length := ⟨_, rfl⟩
  have hN1 : 1 ≤ N := hN ▸ once_some hC.some
  have hNq : N ≤ qs.length := hN ▸ once_few qs
  have hq3 := hC.few
  have hk : CallKept rt S σ T pool wp' tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ1 lines ((sp, 8 * qs.length) :: own1) st.data := hown1 ▸ h.since.kept
  have hfx : RecFixed a m0 st.data := fixed_keep (N := recFrame + 8 + 8) h.since.frame hC.fixed (hk.rsp.trans hC.fixed.rsp.symm) (by decide) (by decide)
  have fx : ∀ {o v : Nat}, (o, v) ∈ recFixed a → FrWord m0 o v st.data := fun {o v} hm ↦ by
    have := hfx.words _ hm
    rw [hk.rsp] at this
    exact this
  obtain ⟨⟨_, -, gpw, glen, -⟩, hus⟩ := h.stay.positions.1
  rw [← fr_off] at gpw glen
  have v1 := vec_cap h.stay.positions.1.1 h.stay.positions.2
  have v2' := vec_cap h.stay.rows.1.1 h.stay.rows.2
  have hl0 : 1 ≤ (leaves a qs).length := by
    obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ hC.some
    exact List.length_pos_of_mem ((leaf_of (a := a) (qs := qs)).2 q hq)
  have hl1 : (leaves a qs).length ≤ 16000 := by
    have h1 := groups_few (a := a) (qs := qs)
    rw [leaves_length]
    rcases cut_cases a with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> omega
  have hgl := groupWords_length (a := a) (qs := qs)
  have hn64 : a.nLanes ≤ rowWordsOf a.nLanes ∧ rowWordsOf a.nLanes ≤ 64 := by omega
  have hrdi : reg st.data .rdi = BitVec.ofNat 64 N := BitVec.eq_of_toNat_eq (by rw [h.rdi, toNat64 (by omega), hN])
  have hR1 : ∀ x ∈ (a.ps, proverStateBytes) :: (sp, 8 * qs.length) :: own1, x = (a.ps, proverStateBytes) ∨ x ∈ (sp, 8 * qs.length) :: own1 := fun x hx ↦ List.mem_cons.mp hx
  have mgp : (gp, 8 * gc) ∈ (sp, 8 * qs.length) :: own1 := by simp [hown1, openBs]
  have mrp : (rp, 8 * rc) ∈ (sp, 8 * qs.length) :: own1 := by simp [hown1, openBs]
  refine row_head H hAr hS8 hp halloc hSr0 hk hpc h.rbp hrdi ⟨hN1, by omega⟩ hn64 h.row (fx (by simp [recFixed])) h.rowsPtr (ProverAsm.Bus.X64.wordAt_of_usizeAt gpw) (ProverAsm.Bus.X64.wordAt_of_usizeAt glen) (fx (by simp [recFixed])) hr
    (fun _ hx ↦ .inr hx) fun st1 σ2 tp hpc1 hk1 hno hf1 hs1 w1 w2 r10 r11 r13 rbp rbx rdi r14 hr1 ↦ ?_
  have f : ∀ {o v : Nat}, FrWord m0 o v st.data → clear rowL o = true → o + 8 ≤ recFrame + 8 + 8 → FrWord m0 o v st1.data := fun hw hc ho ↦ hf1.frWord hw hc ho
  have f' : ∀ {o v : Nat}, (o, v) ∈ recFixed a → clear rowL o = true → o + 8 ≤ recFrame + 8 + 8 → FrWord m0 o v st1.data := fun hw hc ho ↦ f (fx hw) hc ho
  obtain ⟨L1, L2⟩ := leaf_of (a := a) (qs := qs)
  let idx : Nat → Nat := fun t ↦ (leaves a qs).idxOf ((sortedOnce qs).getD t 0)
  have hidx : ∀ t (ht : t < (sortedOnce qs).length), ∃ h' : idx t < (leaves a qs).length, (leaves a qs)[idx t] = (sortedOnce qs)[t] := fun t ht ↦ by
    have hm := L2 _ (once_mem.mp (List.getElem_mem ht))
    have e : (sortedOnce qs).getD t 0 = (sortedOnce qs)[t] := List.getD_eq_getElem _ _ ht
    have h1 : idx t < (leaves a qs).length := by
      show List.idxOf ((sortedOnce qs).getD t 0) _ < _
      rw [e]
      exact List.idxOf_lt_length_iff.mpr hm
    refine ⟨h1, ?_⟩
    have h2 : (leaves a qs)[List.idxOf ((sortedOnce qs).getD t 0) (leaves a qs)] = (sortedOnce qs).getD t 0 := List.getElem_idxOf h1
    exact h2.trans e
  have hsp : UsizesAt st1.data.dmem sp (sortedOnce qs) := usizes_stay h.list hs1 (List.mem_cons_of_mem _ List.mem_cons_self) (by omega)
  have hX : UsizesAt st1.data.dmem gp (leaves a qs) := usizes_stay hus hs1 (List.mem_cons_of_mem _ mgp) (by omega)
  have hG := ks_has (d := st1.data) ((ks_eqs hs1 (List.mem_cons_of_mem _ mrp) (by omega)).ks h.stay.rows.1.2)
  rw [hgl] at hG
  have hps : ∀ {x : BitVec 64 × Nat}, x ∈ (tp, 24 * N) :: (sp, 8 * qs.length) :: own1 → x ≠ (a.ps, proverStateBytes) := fun {x} hx e ↦
    hk1.own_ps H hx (q := a.ps) (by rw [e]; exact inRange_self (show 0 < proverStateBytes by decide)) (inRange_self (by decide))
  have C : RowCx a.ps m0 ((tp, 24 * N) :: (sp, 8 * qs.length) :: own1) ((sp, 8 * qs.length) :: own1) sp gp rp tp (8 * qs.length) (8 * gc) (8 * rc) (fun i ↦ (sortedOnce qs).getD i 0) (fun i ↦ (leaves a qs).getD i 0)
      (fun i ↦ ((groupWords a qs).getD i 0).lane.toNat) idx (leaves a qs).length a.nLanes (rowWordsOf a.nLanes) N (fv m0 st.data 72) st1.data := {
    hQ := hN ▸ usizesAt_has hsp
    hX := usizesAt_has hX
    hG := hG
    bQ := ⟨List.mem_cons_self, by omega⟩
    bX := ⟨mgp, by omega⟩
    bG := ⟨mrp, by rw [← hgl]; omega⟩
    bT := ⟨List.mem_cons_self, fun hx ↦ (List.mem_cons.mp hx).elim (fun e ↦ hps List.mem_cons_self e) hno⟩
    hR := fun x hx ↦ List.mem_cons_of_mem _ hx
    sizes := ⟨d4, hn64.1, hn64.2, hN1, by omega, hl0, by omega⟩
    mono := fun i j hij hj ↦ by
      show (leaves a qs).getD i 0 < (leaves a qs).getD j 0
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hj]
      exact List.pairwise_iff_getElem.mp L1 i j _ _ hij
    mem := fun t ht ↦ by
      obtain ⟨h1, h2⟩ := hidx t (by omega)
      refine ⟨h1, ?_⟩
      show (leaves a qs).getD (idx t) 0 = (sortedOnce qs).getD t 0
      rw [List.getD_eq_getElem _ _ h1, h2, List.getD_eq_getElem _ _ (by omega)]
    words := fun p hp ↦ by
      have w72 : FrWord m0 72 (fv m0 st.data 72) st.data := ⟨h.rbx.1, rfl⟩
      have neg : ∀ x : Nat, wordOfInt (-(x : Int)) = (0 - BitVec.ofNat 64 x).toNat := fun x ↦ by
        unfold wordOfInt
        rw [BitVec.ofInt_neg, BitVec.ofInt_natCast]
        exact congrArg BitVec.toNat (BitVec.zero_sub _).symm
      simp only [rowW, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact f (o := 16) h.row (by decide) (by decide)
      · exact w1.1
      · exact f (o := 72) w72 (by decide) (by decide)
      · exact w1.2.1
      · exact w2.1
      · exact w2.2.1
      · exact w2.2.2.1
      · exact w2.2.2.2.1
      · exact f' (o := 368) (by simp [recFixed]) (by decide) (by decide)
      · exact w2.2.2.2.2
      · exact f (o := 560) h.rowsLen (by decide) (by decide)
      · exact f' (o := 672) (by simp [recFixed]) (by decide) (by decide)
      · exact f' (o := 680) (by simp [recFixed]) (by decide) (by decide)
      · exact f' (o := 2024) (by simp [recFixed]) (by decide) (by decide)
      · exact f' (o := 2032) (by simp [recFixed]) (by decide) (by decide)
      · exact f' (o := 2592) (by simp [recFixed]) (by decide) (by decide)
      · exact f' (o := 2600) (by simp [recFixed]) (by decide) (by decide)
      · exact neg a.nLanes ▸ f' (o := 2608) (by simp [recFixed]) (by decide) (by decide) }
  refine row_loop H hAr hp halloc hSr0 (fun _ hx ↦ .inr hx) (own := (tp, 24 * N) :: (sp, 8 * qs.length) :: own1) (R := (sp, 8 * qs.length) :: own1) List.mem_cons_self
    (fun st2 σ3 bs hpc2 h2 r102 rbp2 w72 r82 hr2 ↦ ?_) N 0 (Nat.zero_add N) hN1 σ2 (fun _ ↦ 0) st1 ⟨hk1, C, fun _ hx ↦ absurd hx (Nat.not_lt_zero _), fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, rfl⟩ hpc1 r10 r11 r13 rbp rbx rdi hr1
  have F2 : FrSame m0 recFrame (recFrame + 8 + 8) rowL st.data.dmem st2.data.dmem := (hf1.trans h2.frame).mono (by decide)
  have S2 : OwnSame ((a.ps, proverStateBytes) :: (sp, 8 * qs.length) :: own1) st.data.dmem st2.data.dmem := hs1.trans h2.same
  have kw : ∀ {o v : Nat}, FrWord m0 o v st.data → clear rowL o = true → o + 8 ≤ recFrame + 8 + 8 → FrWord m0 o v st2.data := fun hw hc ho ↦ F2.frWord hw hc ho
  have hmo : ∀ x ∈ (localBs a qs lp ++ openBs qs wp vp rp gp wc rc gc), x ∈ (a.ps, proverStateBytes) :: (sp, 8 * qs.length) :: own1 := fun x hx ↦
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hown1 ▸ List.mem_append_left _ hx))
  refine .done _ (.inl ⟨hr2, hpc2, σ3, tp, bs, ⟨⟨?_, (h.since.frame.trans F2).mono (by decide), h.since.same.trans (S2.sub fun x hx ↦ ?_)⟩, h.stay.keep F2 (by decide) S2 (hmo _ (by simp [openBs])) (hmo _ (by simp [openBs])) (hmo _ (by simp [openBs])) (h2.r14.trans r14),
    h.groups.keep F2 (by decide) S2 (hmo _ (by simp [openBs])), kw h.n (by decide) (by decide), kw h.nodesPtr (by decide) (by decide), kw h.nodesLen (by decide) (by decide), ?_, kw h.size (by decide) (by decide),
    usizes_stay h.list S2 (List.mem_cons_of_mem _ List.mem_cons_self) (by omega), hN ▸ h2.frame.frWord w1.2.2.1 (by decide) (by decide), h2.frame.frWord w1.2.2.2 (by decide) (by decide), fun t ht ↦ ?_, rbp2, hN ▸ r102, hN ▸ r82, w72⟩⟩)
  · have := h2.kept
    rw [hN, hown1] at this
    simpa using this
  · exact (List.mem_cons.mp hx).elim (fun e ↦ e ▸ List.mem_cons_self) fun hx ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hown1 ▸ List.mem_append_right _ hx))
  · exact h.nodes.keep hC.some S2 fun hc ↦ hmo _ (by simp [localBs, hc])
  · obtain ⟨⟨t1, t2, t3⟩, t4⟩ := h2.toks t (by omega)
    obtain ⟨i1, i2⟩ := hidx t ht
    have hl : ((rowK a (sortedOnce qs)[t]).flatMap K.toBytes).length = 8 * a.nLanes := by rw [ks_len]; simp [rowK]
    have hm := (h2.kept.la.2.2 _ (h2.kept.own.live _ (List.mem_append_left _ (mem_news.mpr ⟨t, by omega, rfl⟩)))).1
    exact ⟨hl ▸ t1, t2, hl ▸ t3, row_bytes i1 i2 hn64.1 rfl t4 hm⟩

end

end

#guard_axioms rows_listed

end ProverAsm.Whir.Rec.OpenFirst
