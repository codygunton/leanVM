module

public import ProverAsm.Whir.Rec.OpenFirst.PathEnd
public import ProverAsm.Whir.Rec.OpenLater.Back
import all ProverAsm.Whir.Rec.OpenFirst.PathFreeWalks
import ProverAsm.Whir.Rec.OpenFirst.PathFrees
import ProverAsm.Whir.Rec.OpenFirst.PathLast
import ProverAsm.Whir.Rec.OpenFirst.Specified
import ProverAsm.Whir.Rec.OpenFirst.Fill
import ProverAsm.Whir.Rec.OpenFirst.FillModel
import ProverAsm.Whir.Rec.OpenFirst.LocalModel
import ProverAsm.Whir.Rec.Kit.Stage
import ProverAsm.Whir.Rec.OpenLater.Assemble
import ProverAsm.Model.Whir.Recursive.LevelFacts
import ProverAsm.Heavy

/-!
# The openings of level 0 (x86-64)

`open_first`: from the return of `powers` (directive 3244, `AtQueried`) each run of level 0 comes to block `_712` (directive 4367, `AtOpened`), with the canonical opening of the stack's tree at the queries in
the transcript and the opened rows as scalars, or the process ends at a refused allocation. `opened_added` is its second half, from 4299, where the opening's bytes are made.
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover
open ProverAsm.Runtime hiding digestBytes
open LeanVM.Protocol.KeccakHash hiding digestBytes
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit
open ProverAsm.Whir.Rec.OpenLater (vecBlock add_pre)
open ProverAsm.Model.Merkle (flatStart)
open ProverAsm.Model.Whir.Recursive (LevelState levelAt queriesAt openedAt rowLanes0)
open ProverAsm.Statement.Keccak (KeccakFSpec LeafHashSpec HashManySpec leafHashStack)
open Deployment.C4.Target (L0RowsBacking)
open ProverX64V3Clmul.Whir.Open
open ProverX64V3Clmul.Whir.Open.GrowVecs (GrowVecsSpec)
open ProverX64V3Clmul.Whir.JoinBytes (JoinSpec)
open ProverAsm.Whir.Rec.Rounds (kept_sub off_stack)

set_option linter.unusedSectionVars false

@[expose] public section

/-- **The openings of level 0 are done**: the machine is at block `_712`, in the model's state after the level's openings. The rows are the live lanes of the opened leaves of the stack's tree, as scalars, with
zeros up to 64. -/
def OpenedZero [Host] (k : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : RecArgs) (W : Array E) (m0 : MachineData)
    (level next : Whir.Level) (z : List E) (qs : List Nat) (lam : E) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 4367) ∧ ∃ σ' own s, openedAt keccakF1600 a.levels (recStart a W) 0 = some (s, z, qs, lam) ∧
    AtOpened rt S σ T pool wp tb cell sc a m0 σ' own 0 level next (recStart a W) s z qs lam (qs.flatMap fun q ↦ rowLanes0 a.nLanes 64 ((stackTree a.μ a.ρ a.stack).word q)) st.data

end

/-! ## The sizes of level 0 -/

theorem first_table : ∀ μ < 31, ∀ ρ < 5, ((Whir.ladder μ ρ).getD []).head?.all (fun l ↦ l.fold == 6 && (l.logInvRate == ρ && (Nat.ble 1 l.queries && Nat.ble l.queries 1000))) = true := by decide +kernel

public theorem first_level {μ ρ : Nat} {levels : List Whir.Level} {level : Whir.Level} (h : Whir.ladder μ ρ = some levels) (hv : levels[0]? = some level) :
    level.fold = 6 ∧ level.logInvRate = ρ ∧ 1 ≤ level.queries ∧ level.queries ≤ 1000 := by
  obtain ⟨hμ, -, hρ⟩ := ProverAsm.Model.Whir.Recursive.ladder_range h
  have ht := first_table μ hμ ρ hρ
  rw [h, Option.getD_some, List.head?_eq_getElem?, hv] at ht
  simpa using ht

theorem code4367 : recCode[4367]? = some (.label ".LWhirRecursiveProverWithPreparedBasis_712") := by decide +kernel

theorem callee_add : "_RNvMNtCsfJm4CibwiLm_29fiat_shamir_prover_x86v3clmul10transcriptNtB2_11ProverState18add_merkle_opening" ∈ recCallees := callee_of_site 4316 (by decide +kernel) (by decide +kernel)

/-! ## The held blocks -/

section
variable {a : RecArgs} {qs : List Nat} {m0 : MachineData}

theorem mem_optB {c n : Nat} {p : BitVec 64} {b : BitVec 64 × Nat} : b ∈ optB c p n ↔ c ≠ 0 ∧ b = (p, n) := by
  unfold optB
  split <;> simp_all

theorem optB_some {c n : Nat} {p : BitVec 64} (h : c ≠ 0) : optB c p n = [(p, n)] := by unfold optB; exact ite_eq_right h

theorem optB_filter {j : Nat} (hj : 0 < j) (c : Nat) (p : BitVec 64) : optB c p (j * c) = [(p, j * c)].filter fun b ↦ 0 < b.2 := by
  by_cases h : c = 0
  · subst h; simp [optB]
  · rw [optB_some h, List.filter_cons_of_pos (by exact decide_eq_true (Nat.mul_pos hj (Nat.pos_of_ne_zero h))), List.filter_nil]

/-- Word `o` of the caller's `ProverData`. -/
def dw (a : RecArgs) (m0 : MachineData) (o : Nat) : Nat := wordOf m0.dmem (off a.data o) 8

/-- The blocks of the stack's commitment, in the order in which the code frees them. -/
def dropBs (a : RecArgs) (m0 : MachineData) : List (BitVec 64 × Nat) :=
  optB (dw a m0 72) a.dataBufs.ev (8 * dw a m0 72) ++ (optB (dw a m0 96) a.dataBufs.tb (tableBytes * dw a m0 96) ++
    (optB (if wordOf m0.dmem a.data 8 = 2 then 0 else dw a m0 48) (BitVec.ofNat 64 (dw a m0 56)) (8 * dw a m0 48) ++ (optB (dw a m0 120) a.dataBufs.nodes (32 * dw a m0 120) ++
      optB (if wordOf m0.dmem a.data 8 = 2 then wordOf m0.dmem a.stackVec 8 else 0) (if wordOf m0.dmem a.data 8 = 2 then a.stackBuf else 8#64) (8 * wordOf m0.dmem a.stackVec 8))))

theorem drop_blocks [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {W : Array E} (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) :
    (∀ b ∈ dropBs a m0, b ∈ a.openedBlocks m0.dmem) ∧ (dropBs a m0).Nodup := by
  obtain ⟨-, -, -, -, -, -, d7⟩ := dom_facts hE
  have hN0 := hE.takenApart
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hsv, -⟩ := hE.pre
  have hst : 0 < wordOf m0.dmem a.stackVec 8 := by
    obtain ⟨c, h0, -, -, hl, -⟩ := hsv.1
    rw [usize_word h0]
    omega
  have tb0 : 0 < tableBytes := by decide
  by_cases ht : wordOf m0.dmem a.data 8 = 2
  · have hD : dropBs a m0 = [(a.dataBufs.ev, 8 * dw a m0 72), (a.dataBufs.tb, tableBytes * dw a m0 96), (a.dataBufs.nodes, 32 * dw a m0 120), (a.stackBuf, 8 * wordOf m0.dmem a.stackVec 8)].filter fun b ↦ 0 < b.2 := by
      unfold dropBs
      rw [ite_eq_left ht, ite_eq_left ht, ite_eq_left ht, optB_filter (by decide), optB_filter tb0, optB_filter (by decide), optB_filter (by decide), show optB 0 (BitVec.ofNat 64 (dw a m0 56)) (8 * dw a m0 48) = [] from rfl, List.nil_append,
        ← List.filter_append, ← List.filter_append, ← List.filter_append]
      rfl
    have htk : (dropBs a m0).Perm (a.taken m0.dmem) := by
      rw [hD]
      unfold RecArgs.taken
      rw [ite_eq_left ht, List.append_nil]
      exact (List.perm_append_comm (l₁ := [(a.dataBufs.ev, 8 * dw a m0 72), (a.dataBufs.tb, tableBytes * dw a m0 96), (a.dataBufs.nodes, 32 * dw a m0 120)]) (l₂ := [(a.stackBuf, 8 * wordOf m0.dmem a.stackVec 8)])).filter _
    exact ⟨fun b hb ↦ List.mem_filter.mpr ⟨htk.mem_iff.mp hb, decide_eq_true (.inr ht)⟩, htk.nodup_iff.mpr (List.Nodup.of_map _ hN0)⟩
  · have hD : dropBs a m0 = [(a.dataBufs.ev, 8 * dw a m0 72), (a.dataBufs.tb, tableBytes * dw a m0 96), (BitVec.ofNat 64 (dw a m0 56), 8 * dw a m0 48), (a.dataBufs.nodes, 32 * dw a m0 120)].filter fun b ↦ 0 < b.2 := by
      unfold dropBs
      rw [ite_eq_right ht, ite_eq_right ht, ite_eq_right ht, optB_filter (by decide), optB_filter tb0, optB_filter (by decide), optB_filter (by decide), show optB 0 8#64 (8 * wordOf m0.dmem a.stackVec 8) = [] from rfl, List.append_nil,
        ← List.filter_append, ← List.filter_append, ← List.filter_append]
      rfl
    have htk : a.taken m0.dmem = (a.stackBuf, 8 * wordOf m0.dmem a.stackVec 8) ::
        [(a.dataBufs.ev, 8 * dw a m0 72), (a.dataBufs.tb, tableBytes * dw a m0 96), (a.dataBufs.nodes, 32 * dw a m0 120), (BitVec.ofNat 64 (dw a m0 56), 8 * dw a m0 48)].filter fun b ↦ 0 < b.2 := by
      unfold RecArgs.taken
      rw [ite_eq_right ht]
      exact List.filter_cons_of_pos (by exact decide_eq_true (show 0 < 8 * _ by omega))
    have hpm : (dropBs a m0).Perm ([(a.dataBufs.ev, 8 * dw a m0 72), (a.dataBufs.tb, tableBytes * dw a m0 96), (a.dataBufs.nodes, 32 * dw a m0 120), (BitVec.ofNat 64 (dw a m0 56), 8 * dw a m0 48)].filter fun b ↦ 0 < b.2) := by
      rw [hD]
      exact (((List.Perm.swap _ _ _).cons _).cons _).filter _
    rw [htk, List.map_cons] at hN0
    obtain ⟨n1, n2⟩ := List.nodup_cons.mp hN0
    have nm : ∀ b ∈ dropBs a m0, b.1 ≠ a.stackBuf := fun b hb he ↦ by
      have := List.mem_map_of_mem (f := (·.1)) (hpm.mem_iff.mp hb)
      rw [he] at this
      exact n1 this
    exact ⟨fun b hb ↦ List.mem_filter.mpr ⟨htk ▸ List.mem_cons_of_mem _ (hpm.mem_iff.mp hb), decide_eq_true (.inl (nm b hb))⟩, hpm.nodup_iff.mpr (List.Nodup.of_map _ n2)⟩

theorem local_opt {lp : BitVec 64} (h : 0 < (leaves a qs).length) : localBs a qs lp = optB (flatStart (leaves a qs).length (cutOf (dom a))) lp (32 * flatStart (leaves a qs).length (cutOf (dom a))) := by
  unfold localBs
  rcases cut_cases a with ⟨e, -⟩ | ⟨e, -⟩
  · rw [e, show flatStart (leaves a qs).length 0 = 0 by simp [flatStart]]
    rfl
  · have h0 : flatStart (leaves a qs).length 4 ≠ 0 := by
      unfold flatStart
      rw [Nat.shiftRight_eq_div_pow]
      omega
    rw [e, optB_some h0]
    rfl

theorem order1 {α : Type} {s w r g v j : α} {L D V M own : List α} (h : (j :: s :: (L ++ [w, v, r, g] ++ own)).Nodup) (hD : ∀ b ∈ D, b ∈ own) (hV : ∀ b ∈ V, b ∈ own) (hM : ∀ b ∈ M, b ∈ own) (nD : D.Nodup) (nV : V.Nodup)
    (nM : M.Nodup) (d1 : ∀ b ∈ D, b ∉ V) (d2 : ∀ b ∈ D, b ∉ M) (d3 : ∀ b ∈ V, b ∉ M) : ([s] ++ (L ++ ([w] ++ (D ++ ([r] ++ ([g] ++ (v :: j :: (V ++ M)))))))).Nodup := by
  simp only [List.nodup_append, List.nodup_cons, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true, not_or] at h ⊢
  grind

theorem order3 {α : Type} {b r g v j : α} {D M : List α} (h : (D ++ ([r] ++ ([g] ++ (v :: j :: ([b] ++ M))))).Nodup) (hb : b ∈ D ++ ([r] ++ ([g] ++ (v :: j :: M)))) : False := by
  simp only [List.nodup_append, List.nodup_cons, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true, not_or] at h hb
  grind

theorem order4 {α : Type} {b r g v j : α} {D V M : List α} (h : b ∈ D ++ ([r] ++ ([g] ++ (v :: j :: M)))) : b ∈ D ++ ([r] ++ ([g] ++ (v :: j :: (V ++ M)))) := by
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  grind

theorem order5 {α : Type} {b u r g v j : α} {D M : List α} (h : b ∈ D ++ ([r] ++ ([g] ++ (u :: v :: j :: M)))) : b = u ∨ b ∈ D ++ ([r] ++ ([g] ++ (v :: j :: M))) := by
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  grind

theorem order2 {α : Type} {u r g v j : α} {D V M : List α} (h : (D ++ ([r] ++ ([g] ++ (v :: j :: (V ++ M))))).Nodup) (hu : ∀ b ∈ D ++ ([r] ++ ([g] ++ (v :: j :: M))), b ≠ u) :
    (D ++ ([r] ++ ([g] ++ (u :: v :: j :: M)))).Nodup := by
  simp only [List.nodup_append, List.nodup_cons, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true, not_or] at h hu ⊢
  grind

end

public section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ1 σ2 : RtState} {T : Nat} {pool wp' tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 mQ mS : MachineData} {own : List (BitVec 64 × Nat)} {k : Nat} {qs : List Nat} {gc rc wc qc : Nat} {qp gp rp vp wp lp sp tp : BitVec 64} {bs : Nat → BitVec 64} {lines : Nat → BitVec 64 × Nat} {s0 st : MachineState}
  {level next : Whir.Level} {s : LevelState} {z : List E} {lam : E}

/-- **From the opening's bytes to block `_712`**, at level 0. -/
theorem opened_added (hp : Placed recCode k) (hfree : FreeSpec rt Sr) (hadd : AddOpeningSpec rt Sr) (hSr0 : Sr + (recFrame + 16) ≤ S) (hE : RecEntry rt S σ T pool wp' tb cell sc a W m0) (hI : RecImage S σ T pool wp' tb cell sc a m0)
    (htb : sc.tbs 0 = tb) (hv : a.levels[0]? = some level) (hnx : a.levels[1]? = some next) (hqs : queriesAt keccakF1600 a.levels (recStart a W) 0 = some (s, z, qs, lam))
    (h : AtQueried rt S σ T pool wp' tb cell sc a m0 σ1 own 0 level next (recStart a W) s z qs lam mQ) (hC : OpenCx a m0 mQ own qp qc qs)
    (hL : ListAt rt S σ T pool wp' tb cell sc a m0 mQ own qs (eWord (oodSent s z) 2) σ2 lines gp rp vp wp lp sp tp bs gc rc wc mS)
    (hB : BytesMade rt S σ T pool wp' tb cell sc a m0 mS own qs lines gp rp vp wp lp sp gc rc wc st.data) (hpc : st.pc = Host.addrOf (k + 4299)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ OpenedZero k rt S σ T pool wp' tb cell sc a W m0 level next z qs lam st' ∨ StageStop (recStage k) s0 st') st := by
  have hfr : recFrame = 7816 := rfl
  have hS8 : recFrame + 8 ≤ S := by omega
  have hSr : Sr + (recFrame + 8) ≤ S := by omega
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := dom_facts hE
  have hl : Whir.ladder a.μ a.ρ = some a.levels := hE.pre.2.2.2.2.2.2.2.1
  have hpd := hE.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨f6, r0, q1, q2⟩ := first_level hl hv
  obtain ⟨-, r3, -, -, -⟩ := ProverAsm.Model.Whir.Recursive.level_ok hl (by omega) hnx
  have hcs : (recStart a W).cs.length = 1 := rfl
  have hbf : levelAt keccakF1600 a.levels (recStart a W) 0 = some (recStart a W) := rfl
  obtain ⟨-, hcsi, -, -⟩ := ProverAsm.Model.Whir.Recursive.queriesAt_facts hbf hv hqs
  have hst : s.cs[0]? = some (stackTree a.μ a.ρ a.stack, a.nLanes) := (hcsi 0 (by omega)).trans rfl
  have hops : s.ps.openings.length = a.openings.length + 0 := ProverAsm.Model.Whir.Recursive.queriesAt_openings hbf hqs
  have hfew := hE.few.1
  have hq0 : 1 ≤ qs.length := List.length_pos_of_ne_nil hC.some
  have hq3 := hC.few
  have h51 : (2 : Nat) ^ 50 < 2 ^ 51 := by decide
  -- The state at the queries.
  obtain ⟨lines1, hk0⟩ := h.base.kept
  obtain ⟨sg, pb, hsg, hps, hpb, hnames, hheld⟩ := h.base.transcript
  have hpos : ∀ b ∈ own, 0 < b.2 := fun b hb ↦ (hk0.la.2.2 _ (hk0.own.live _ hb)).2.2.2.2.1
  -- The state at 4299.
  obtain ⟨σ3, jp, jc, hJ⟩ := hB
  have hk1 := hJ.kept
  have hl0 : 0 < (leaves a qs).length := by
    obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ hC.some
    exact List.length_pos_of_mem ((leaf_of (a := a) (qs := qs)).2 q hq)
  have v1 := vec_cap hL.stay.positions.1.1 hL.stay.positions.2
  have v2 := vec_cap hL.stay.rows.1.1 hL.stay.rows.2
  have hg0 := groups_pos (a := a) hC.some
  have hg1 := hL.groups.size
  have hrw : 0 < rowWordsOf a.nLanes ∧ a.nLanes ≤ rowWordsOf a.nLanes ∧ rowWordsOf a.nLanes ≤ 64 := by
    obtain ⟨j, j1, j8, hj, hjn⟩ := row_bounds d4 d5
    omega
  have hrl : 0 < (groupWords a qs).length := by rw [groupWords_length]; exact Nat.mul_pos hrw.1 hl0
  have hsame1 : OwnSame (restBs a qs lp wp vp rp gp wc rc gc own) mS.dmem st.data.dmem := hJ.same.sub fun _ hb ↦ List.mem_cons_of_mem _ hb
  have hStay := hL.stay.keep hJ.frame (by decide) hsame1 (by simp [restBs, openBs]) (by simp [restBs, openBs]) (by simp [restBs, openBs]) hJ.r14
  have hGr := hL.groups.keep hJ.frame (by decide) hsame1 (by simp [restBs, openBs])
  have hfQ := hL.since.frame.trans hJ.frame
  have hsQ : OwnSame ((a.ps, proverStateBytes) :: own) mQ.dmem st.data.dmem := hL.since.same.trans (hJ.same.sub fun b hb ↦ by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (by simp [restBs, hb]))
  have hfx : RecFixed a m0 st.data := fixed_keep (N := recFrame + 8 + 8) hfQ hC.fixed (hk1.rsp.trans hC.fixed.rsp.symm) (by decide) (by decide)
  have wit : ∀ {o d : Nat}, (o, d) ∈ recWitnessWords → FrWord m0 o (dw a m0 d) st.data := fun {o d} hm ↦ by
    have := hfx.witness _ hm
    rw [hk1.rsp] at this
    exact this
  have hps7824 : FrWord m0 7824 a.ps.toNat st.data := by
    have := hfx.words (7824, a.ps.toNat) (by simp [recFixed])
    rw [hk1.rsp] at this
    exact this
  -- The words of the stack's commitment.
  have e72 : dw a m0 80 = a.dataBufs.ev.toNat := by
    obtain ⟨-, ⟨⟨⟨_, -, h8, -⟩, -⟩, -⟩, -⟩ := hpd
    rw [off_off] at h8
    exact usize_word h8
  have e96 : dw a m0 104 = a.dataBufs.tb.toNat := by
    obtain ⟨-, ⟨-, ⟨_, -, h8, -⟩, -⟩, -⟩ := hpd
    rw [off_off, off_off] at h8
    exact usize_word h8
  have e120 : dw a m0 128 = a.dataBufs.nodes.toNat := by
    obtain ⟨-, -, ⟨⟨_, -, h8, -⟩, -⟩, -⟩ := hpd
    rw [off_off] at h8
    exact usize_word h8
  have e56 : (BitVec.ofNat 64 (dw a m0 56)).toNat = dw a m0 56 := toNat_of (word_lt _ _)
  have ht3 : wordOf m0.dmem a.data 8 < 3 := by
    obtain ⟨⟨-, -, -, _, _, -, -, -, -, hc⟩, -⟩ := hpd
    rcases hc with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ <;> rw [usize_word h0] <;> decide
  have hbx : reg st.data .rbx = BitVec.ofNat 64 (wordOf m0.dmem a.data 8) := by
    refine hJ.rbx.trans (BitVec.eq_of_toNat_eq ?_)
    rw [toNat_of (by omega)]
    have h1 := hL.rbx.2
    have h2 := (hL.since.frame.frWord h.opened.tag (by decide) (by decide)).2
    rw [ite_eq_left rfl] at h2
    exact h1.symm.trans h2
  have hmsg : FrWord m0 448 (if wordOf m0.dmem a.data 8 = 2 then wordOf m0.dmem a.stackVec 8 else 0) st.data ∧ FrWord m0 664 (if wordOf m0.dmem a.data 8 = 2 then a.stackBuf else 8#64).toNat st.data := by
    have hm := h.opened.msg
    by_cases ht : wordOf m0.dmem a.data 8 = 2
    · rw [ite_eq_left ⟨rfl, ht⟩] at hm
      rw [ite_eq_left ht, ite_eq_left ht]
      exact ⟨hfQ.frWord hm.1 (by decide) (by decide), hfQ.frWord hm.2.1 (by decide) (by decide)⟩
    · rw [ite_eq_right fun hx ↦ ht hx.2] at hm
      rw [ite_eq_right ht, ite_eq_right ht]
      exact ⟨hfQ.frWord hm.1 (by decide) (by decide), hfQ.frWord hm.2.1 (by decide) (by decide)⟩
  -- The held blocks, in the order of the frees.
  obtain ⟨b1, b2⟩ := drop_blocks hE
  have hobo : ∀ b ∈ a.openedBlocks m0.dmem, b ∈ own := hC.opened
  obtain ⟨V, hV⟩ : ∃ x, x = optB pb.openings.2 pb.openings.1 (24 * pb.openings.2) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ x, x = midBs a m0 pb own := ⟨_, rfl⟩
  have hVm : ∀ b ∈ V, b = vecBlock pb ∧ vecBlock pb ∈ pb.blocks := fun b hb ↦ by
    rw [hV] at hb
    obtain ⟨h0, he⟩ := mem_optB.mp hb
    exact ⟨he, blocks_mem.mpr ⟨Nat.mul_pos (by decide) (Nat.pos_of_ne_zero h0), .inr (.inl rfl)⟩⟩
  have hdV : ∀ b ∈ dropBs a m0, b ∉ V := fun b hb hx ↦ by
    obtain ⟨he, hx⟩ := hVm b hx
    have hn := (List.nodup_append.mp hnames).2.2
    refine hn b.1 ?_ _ (List.mem_map_of_mem hx) (by rw [he])
    have : b.1 ∈ openedBufs a m0 0 mQ := by
      unfold openedBufs
      rw [ite_eq_left rfl]
      exact List.mem_map_of_mem (b1 b hb)
    simp [this]
  have hnd1 := own_nodup hk1.own hk1.la
  have hndo := own_nodup hk0.own hk0.la
  have hX := order1 (s := (sp, 8 * qs.length)) (w := (wp, 8 * wc)) (r := (rp, 8 * rc)) (g := (gp, 8 * gc)) (v := (vp, 24 * (64 * qs.length))) (j := (jp, jc)) (L := localBs a qs lp) (D := dropBs a m0) (V := V) (M := M) (own := own) hnd1
    (fun b hb ↦ hobo b (b1 b hb)) (fun b hb ↦ (hVm b hb).1 ▸ hpb _ (hVm b hb).2) (fun b hb ↦ (mem_mid.mp (hM ▸ hb)).1) b2 (by rw [hV]; unfold optB; split <;> simp) (hM ▸ hndo.filter _) hdV
    (fun b hb hx ↦ (mem_mid.mp (hM ▸ hx)).2.2 (b1 b hb)) fun b hb hx ↦ (mem_mid.mp (hM ▸ hx)).2.1 (hVm b hb).1
  obtain ⟨Y, hY⟩ : ∃ x, x = [(rp, 8 * rc)] ++ ([(gp, 8 * gc)] ++ ((vp, 24 * (64 * qs.length)) :: (jp, jc) :: (V ++ M))) := ⟨_, rfl⟩
  rw [← hY] at hX
  have hk2 := kept_sub hk1 (own' := [(sp, 8 * qs.length)] ++ (localBs a qs lp ++ ([(wp, 8 * wc)] ++ (dropBs a m0 ++ Y)))) (fun b hb ↦ by
    have hV' : ∀ b ∈ V, b ∈ own := fun b hb ↦ (hVm b hb).1 ▸ hpb _ (hVm b hb).2
    have hM' : ∀ b ∈ M, b ∈ own := fun b hb ↦ (mem_mid.mp (hM ▸ hb)).1
    have hD' : ∀ b ∈ dropBs a m0, b ∈ own := fun b hb ↦ hobo b (b1 b hb)
    rw [hY] at hb
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    have key : b ∈ (jp, jc) :: (sp, 8 * qs.length) :: (localBs a qs lp ++ [(wp, 8 * wc), (vp, 24 * (64 * qs.length)), (rp, 8 * rc), (gp, 8 * gc)] ++ own) := by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      rcases hb with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
      · exact .inr (.inl hb)
      · exact .inr (.inr (.inl (.inl hb)))
      · exact .inr (.inr (.inl (.inr (.inl hb))))
      · exact .inr (.inr (.inr (hD' b hb)))
      · exact .inr (.inr (.inl (.inr (.inr (.inr (.inl hb))))))
      · exact .inr (.inr (.inl (.inr (.inr (.inr (.inr hb))))))
      · exact .inr (.inr (.inl (.inr (.inr (.inl hb)))))
      · exact .inl hb
      · exact .inr (.inr (.inr (hV' b hb)))
      · exact .inr (.inr (.inr (hM' b hb)))
    exact key) hX
  rw [← optB_some (c := qs.length) (by omega), ← optB_some (c := wc) (by omega), local_opt hl0] at hk2
  refine frees_lists hp hfree hSr H hAr hk2 hpc hr hJ.rbp hStay.count (hJ.frame.frWord hL.nodesLen (by decide) (by decide)) (hJ.frame.frWord hL.nodesPtr (by decide) (by decide)) hGr.cap hGr.ptr fun st3 σ4 hpc3 h3 r15 hr3 ↦ ?_
  -- The walk to the call of `add_merkle_opening`.
  have hX3 : (dropBs a m0 ++ Y).Nodup := own_nodup h3.kept.own h3.kept.la
  have hg : g1 (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) (reg st3.data .r15) 0 17 = rspOf m0 - BitVec.ofNat 64 (recFrame + 8) := rfl
  have hA := one_tB 4313 [(.r15, .var 18)] [] 4317
  refine frame_walk H hAr h3.kept hS8 hp f4313 hA hg hpc3 (fun p hp' ↦ ?_) (fun w hw ↦ absurd hw List.not_mem_nil) ⟨rfl, trivial⟩ hr3 ⟨fun st4 hl4 hr4 ↦ ?_, trivial⟩
  · rcases List.mem_cons.mp hp' with rfl | hp'
    · refine h3.kept.rsp.trans ((ptr_slot hA hg 0).trans ?_).symm
      simp [slot]
    · obtain rfl := List.mem_singleton.mp hp'
      rfl
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := ok_4313
  obtain ⟨hk4, hf4, hx4⟩ := frame_leaf (f' := recFrame + 8) (o := 0) H hAr h3.kept (by omega) hS8 hA hg hl4 p2 (by omega) p1 (by decide)
  have hdi4 : reg st4.data .rdi = a.ps := (leaf_reg hl4 p3).trans (r15.trans hJ.r15)
  have hsi4 : reg st4.data .rsi = fr m0 960 := (leaf_reg hl4 p4).trans (ptr_slot hA hg 960)
  have hf34 : FrSame m0 recFrame (recFrame + 8 + 8) [] st.data.dmem st4.data.dmem := (h3.frame.trans hf4).mono (by decide)
  have hs34 : OwnSame ((a.ps, proverStateBytes) :: (dropBs a m0 ++ Y)) st.data.dmem st4.data.dmem := h3.same.trans (ownSame_off hx4 (off_stack H h3.kept))
  have mV : ∀ b ∈ V, b ∈ dropBs a m0 ++ Y := fun b hb ↦ by simp [hY, hb]
  have mM : ∀ b ∈ M, b ∈ dropBs a m0 ++ Y := fun b hb ↦ by simp [hY, hb]
  have mj : (jp, jc) ∈ dropBs a m0 ++ Y := by simp [hY]
  have mv : (vp, 24 * (64 * qs.length)) ∈ dropBs a m0 ++ Y := by simp [hY]
  have hpbM : ∀ b ∈ pb.blocks, b ≠ vecBlock pb → b ∈ M := fun b hb hne ↦ by
    rw [hM]
    refine mem_mid.mpr ⟨hpb b hb, hne, fun ho ↦ ?_⟩
    refine (List.nodup_append.mp hnames).2.2 b.1 ?_ _ (List.mem_map_of_mem hb) rfl
    have : b.1 ∈ openedBufs a m0 0 mQ := by
      unfold openedBufs
      rw [ite_eq_left rfl]
      exact List.mem_map_of_mem ho
    simp [this]
  have hpbX : ∀ b ∈ pb.blocks, b ∈ dropBs a m0 ++ Y := fun b hb ↦ by
    by_cases he : b = vecBlock pb
    · refine mV b ?_
      rw [hV]
      have h0 : 0 < b.2 := (blocks_mem.mp hb).1
      rw [he] at h0
      have h0 : 0 < 24 * pb.openings.2 := h0
      exact mem_optB.mpr ⟨by omega, he⟩
    · exact mM b (hpbM b hb he)
  have hps4 : ProverStateAt st4.data.dmem a.ps sg s.ps.proof s.ps.openings pb := by
    have h1 : ProverStateAt st.data.dmem a.ps sg s.ps.proof s.ps.openings pb :=
      Eqs.proverState (own := own) (Eqs.ofOwn hsQ (.inr ⟨_, List.mem_cons_self, rfl, Nat.le_refl _⟩)) (hsQ.sub fun _ hx ↦ List.mem_cons_of_mem _ hx) hpb hps
    exact Eqs.proverState (own := dropBs a m0 ++ Y) (Eqs.ofOwn hs34 (.inr ⟨_, List.mem_cons_self, rfl, Nat.le_refl _⟩)) (hs34.sub fun _ hx ↦ List.mem_cons_of_mem _ hx) hpbX h1
  have hby4 : VecBytesAt st4.data.dmem (fr m0 960) jp jc (openingOf a qs) := by
    obtain ⟨y0, y8, y16, y1, y2, y3, y4, y5⟩ := hJ.bytes
    have e := hf34.fr (o := 960) (n := 24) (by decide) (by decide)
    exact ⟨(e.mono (by decide)).usize y0, (e.sub (by decide)).usize y8, (e.sub (by decide)).usize y16, y1, y2, y3, y4, (Eqs.ofOwn hs34 (.inr ⟨(jp, jc), List.mem_cons_of_mem _ mj, rfl, Nat.le_refl _⟩)).bytes y1 y5⟩
  have hjo : (jp, jc) ∉ own := fun hx ↦ (List.nodup_cons.mp hnd1).1 (List.mem_cons_of_mem _ (List.mem_append_right _ hx))
  have hnb : (pb.blocks.map (·.1)).Nodup := (List.nodup_append.mp hnames).2.1
  refine call_step (hadd σ4 sg s.ps.proof s.ps.openings pb jp jc (openingOf a qs)) hl4.2.2.1
    (add_pre (by decide) H hAr hk4 hSr hdi4 hsi4 hps4 hby4 mj hpbX (fun hx ↦ hjo (hpb _ hx)) hnb (by omega)) hr4 (fun st5 hpc5 hsp5 hq5 hr5 ↦ ?_)
    fun st' h1 h2 ↦ .inr (rec_sub callee_add hr4 hl4.2.2.1 h1 h2)
  -- `add_merkle_opening` returned.
  have hvo : vecBlock pb ∈ dropBs a m0 ++ Y ∨ pb.openings.2 = 0 := by
    by_cases h0 : pb.openings.2 = 0
    · exact .inr h0
    · exact .inl (mV _ (by rw [hV]; exact mem_optB.mpr ⟨h0, rfl⟩))
  obtain ⟨σ5, v, hk5, hf5, hs5, hps5, hvn, hsv5⟩ := ProverAsm.Whir.Rec.OpenLater.add_back H hAr hk4 hSr hdi4 hsp5 hvo hq5
  rw [hl4.2.2.2] at hpc5
  have hposX : ∀ b ∈ dropBs a m0 ++ Y, 0 < b.2 := fun b hb ↦ (h3.kept.la.2.2 _ (h3.kept.own.live _ hb)).2.2.2.2.1
  obtain ⟨N, hN⟩ : ∃ x, x = dropBs a m0 ++ ([(rp, 8 * rc)] ++ ([(gp, 8 * gc)] ++ ((vp, 24 * (64 * qs.length)) :: (jp, jc) :: M))) := ⟨_, rfl⟩
  have hNX : ∀ b ∈ N, b ∈ dropBs a m0 ++ Y ∧ b ≠ vecBlock pb := fun b hb ↦ by
    have hin : b ∈ dropBs a m0 ++ Y := by
      rw [hN] at hb
      rw [hY]
      exact order4 hb
    refine ⟨hin, fun he ↦ ?_⟩
    have h0 : pb.openings.2 ≠ 0 := fun h0 ↦ by
      have := hposX b hin
      rw [he] at this
      have : 0 < 24 * pb.openings.2 := this
      omega
    have hVs : V = [vecBlock pb] := hV.trans (optB_some h0)
    rw [hN, he] at hb
    rw [hY, hVs] at hX3
    exact order3 hX3 hb
  have hvN : ∀ b ∈ N, b ≠ (v.1, 24 * v.2) := fun b hb he ↦ by
    obtain ⟨c1, c2⟩ := hNX b hb
    rcases hvn with hx | hx
    · exact c2 (he.trans (by rw [hx]))
    · exact hx (he ▸ c1)
  obtain ⟨Z, hZ⟩ : ∃ x, x = (v.1, 24 * v.2) :: (vp, 24 * (64 * qs.length)) :: (jp, jc) :: M := ⟨_, rfl⟩
  have hnd6 := order2 (u := (v.1, 24 * v.2)) (hY ▸ hX3) (hN ▸ hvN)
  rw [← hZ] at hnd6
  have hsubN : ∀ b ∈ dropBs a m0 ++ ([(rp, 8 * rc)] ++ ([(gp, 8 * gc)] ++ Z)), b = (v.1, 24 * v.2) ∨ b ∈ N := fun b hb ↦ by
    rw [hZ] at hb
    rw [hN]
    exact order5 hb
  have hk6 := kept_sub hk5 (own' := dropBs a m0 ++ ([(rp, 8 * rc)] ++ ([(gp, 8 * gc)] ++ Z))) (fun b hb ↦ by
    rcases hsubN b hb with rfl | hb
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨(hNX b hb).1, decide_eq_true (hNX b hb).2⟩)) hnd6
  rw [← optB_some (c := rc) (by omega), ← optB_some (c := gc) (by omega)] at hk6
  simp only [dropBs, List.append_assoc] at hk6
  have hf35 : FrSame m0 recFrame (recFrame + 8 + 8) [] st.data.dmem st5.data.dmem := (hf34.trans hf5).mono (by decide)
  have w5 : ∀ {o x : Nat}, FrWord m0 o x st.data → o + 8 ≤ 7832 → FrWord m0 o x st5.data := fun hw ho ↦ hf35.frWord hw rfl ho
  have x14 : reg st5.data .r14 = reg st.data .r14 := ((hsv5 .r14 rfl).trans (leaf_reg hl4 p6)).trans h3.r14
  have xbx : reg st5.data .rbx = reg st.data .rbx := ((hsv5 .rbx rfl).trans (leaf_reg hl4 p5)).trans h3.rbx
  obtain ⟨⟨_, -, s8, s16, -⟩, sxs⟩ := hStay.scalars.1
  obtain ⟨⟨_, -, g8, -⟩, -⟩ := hStay.positions.1
  obtain ⟨⟨_, -, o8, -⟩, -⟩ := hStay.rows.1
  rw [← fr_off] at s8 s16 g8 o8
  have hzl : (zeroRows a qs).length = 64 * qs.length := zeroRows_length (by omega) hrw.2.1 hrw.2.2 d6 hC.range
  refine frees_data hp hfree hSr H hAr hk6 hpc5 hr5 ht3 (xbx.trans hbx) (w5 (wit (by decide)) (by decide)) (e72 ▸ w5 (wit (by decide)) (by decide)) (w5 (wit (by decide)) (by decide)) (e96 ▸ w5 (wit (by decide)) (by decide))
    (w5 (wit (by decide)) (by decide)) (by rw [e56]; exact w5 (wit (by decide)) (by decide)) (w5 (wit (by decide)) (by decide)) (e120 ▸ w5 (wit (by decide)) (by decide)) (w5 hmsg.1 (by decide)) (w5 hmsg.2 (by decide))
    (w5 (ProverAsm.Bus.X64.wordAt_of_usizeAt hStay.rows.2) (by decide)) (w5 (ProverAsm.Bus.X64.wordAt_of_usizeAt o8) (by decide)) (cap := 64 * qs.length) (vp := vp) (w5 (ProverAsm.Bus.X64.wordAt_of_usizeAt hStay.scalars.2) (by decide))
    (w5 (ProverAsm.Bus.X64.wordAt_of_usizeAt s8) (by decide)) (by rw [x14, hStay.r14, ← hzl]; exact w5 (ProverAsm.Bus.X64.wordAt_of_usizeAt s16) (by decide)) fun st6 σ6 hpc6 h6 r12 r15' r13 w224 hr6 ↦ ?_
  have hf36 : FrSame m0 recFrame (recFrame + 8 + 8) [(224, 232)] st.data.dmem st6.data.dmem := (hf35.trans h6.frame).mono (by decide)
  refine frees_last hp hfree hSr H hAr h6.kept hpc6 hr6 (hf36.frWord (ProverAsm.Bus.X64.wordAt_of_usizeAt hStay.positions.2) (by decide) (by decide)) (hf36.frWord (ProverAsm.Bus.X64.wordAt_of_usizeAt g8) (by decide) (by decide))
    fun st7 σ7 hpc7 hk7 hf7 hs7 regs w448 w560 w664 hr7 ↦ ?_
  -- Block `_712`.
  have hf37 : FrSame m0 recFrame (recFrame + 8 + 8) [(224, 232), (448, 456), (560, 568), (664, 672)] st.data.dmem st7.data.dmem := (hf36.trans hf7).mono (by decide)
  have hsZ : OwnSame ((a.ps, proverStateBytes) :: Z) st5.data.dmem st7.data.dmem := (h6.same.sub fun b hb ↦ (List.mem_cons.mp hb).elim (fun e ↦ e ▸ List.mem_cons_self) fun hb ↦ List.mem_cons_of_mem _ (List.mem_append_right _ hb)).trans hs7
  have hsN : OwnSame ((vp, 24 * (64 * qs.length)) :: M) st.data.dmem st7.data.dmem := by
    have hNm : ∀ b ∈ (vp, 24 * (64 * qs.length)) :: M, b ∈ N := fun b hb ↦ by
      rw [hN]
      rcases List.mem_cons.mp hb with rfl | hb
      · simp
      · simp [hb]
    refine ((hs34.sub fun b hb ↦ List.mem_cons_of_mem _ (hNX b (hNm b hb)).1).trans (hs5.sub fun b hb ↦ List.mem_filter.mpr ⟨(hNX b (hNm b hb)).1, decide_eq_true (hNX b (hNm b hb)).2⟩)).trans (hsZ.sub fun b hb ↦ List.mem_cons_of_mem _ ?_)
    rw [hZ]
    rcases List.mem_cons.mp hb with rfl | hb
    · simp
    · simp [hb]
  have hv0 : 0 < v.2 := by
    have := hps5.2.2.2.2.2.1
    rw [List.length_append, List.length_singleton] at this
    have : s.ps.openings.length + 1 ≤ v.2 := this
    omega
  have hps7 : ProverStateAt st7.data.dmem a.ps sg s.ps.proof (s.ps.openings ++ [openingOf a qs]) ⟨pb.proof, v, pb.each ++ [(jp, jc)]⟩ := by
    refine Eqs.proverState (own := Z) (Eqs.ofOwn hsZ (.inr ⟨_, List.mem_cons_self, rfl, Nat.le_refl _⟩)) (hsZ.sub fun _ hx ↦ List.mem_cons_of_mem _ hx) (fun x hx ↦ ?_) hps5
    obtain ⟨h0, hx⟩ := blocks_mem.mp hx
    have old : x = pb.proof ∨ x ∈ pb.each → x ∈ Z := fun hx ↦ by
      have hxb : x ∈ pb.blocks := blocks_mem.mpr ⟨h0, hx.imp_right .inr⟩
      rw [hZ]
      refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hpbM x hxb fun he ↦ ?_)))
      have hc : 0 < pb.openings.2 := by
        rw [he] at h0
        have h0 : 0 < 24 * pb.openings.2 := h0
        omega
      have hbn := List.Nodup.of_map _ hnb
      rw [ProverAsm.Whir.Rec.OpenLater.blocks_split hc, List.nodup_middle] at hbn
      refine (List.nodup_cons.mp hbn).1 (show vecBlock pb ∈ _ from ?_)
      rw [← he]
      rcases hx with hx | hx
      · exact List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_singleton.mpr hx, decide_eq_true h0⟩)
      · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hx, decide_eq_true h0⟩)
    rcases hx with hx | hx | hx
    · exact old (.inl hx)
    · rw [hZ, hx]
      exact List.mem_cons_self
    · rcases List.mem_append.mp hx with hx | hx
      · exact old (.inr hx)
      · rw [hZ, List.mem_singleton.mp hx]
        simp
  have hxs7 : EsAt st7.data.dmem vp (zeroRows a qs) := (Eqs.ofOwn hsN (.inr ⟨_, List.mem_cons_self, rfl, by show 24 * _ ≤ 24 * _; rw [hzl]⟩)).es sxs
  have fQ7 : FrSame m0 recFrame (recFrame + 8 + 8) wroteZ mQ.dmem st7.data.dmem := (hfQ.trans hf37).mono (by decide)
  have w7 : ∀ {o x : Nat}, FrWord m0 o x st.data → clear [(224, 232), (448, 456), (560, 568), (664, 672)] o = true → o + 8 ≤ 7832 → FrWord m0 o x st7.data := fun hw hc ho ↦ hf37.frWord hw hc ho
  rw [hZ, hM] at hk7
  have hop := openingOf_eq (a := a) (qs := qs) (by omega) d4 d5 d6 hC.range
  refine .done _ (.inl ⟨hpc7, σ7, _, { s with ps := s.ps.addMerkleOpening (openingOf a qs) }, ?_, opened_zero_of (v := v) h hsg hpb hnames hheld (by omega) hk7 fQ7
    (hM ▸ (hsQ.sub fun b hb ↦ List.mem_cons_of_mem _ (mem_mid.mp (hM ▸ hb)).1).trans (hsN.sub fun b hb ↦ List.mem_cons_of_mem _ hb)) hps7 hxs7 hzl (by rw [f6]; rfl) ⟨hq0, hq3⟩
    (hf7.frWord w224 (by decide) (by decide)) ⟨w448, w664, w560⟩ (w7 hStay.span.1 (by decide) (by decide)) (w7 hStay.span.2 (by decide) (by decide)) (w7 hStay.value2 (by decide) (by decide)) ?_ ?_ ?_ ?_⟩)
  · rw [openedAt, hqs]
    show (s.opened 0 qs).map _ = _
    unfold LevelState.opened
    rw [hst, hop]
    rfl
  · rw [regs .r13 (by simp)]
    exact r13
  · rw [regs .r14 (by simp), h6.r14, x14]
    exact hStay.r14
  · rw [regs .r12 (by simp)]
    exact r12
  · rw [regs .r15 (by simp)]
    exact r15'

/-- **The openings of level 0.** Conditions not shown together: no state is given here that meets all the premises. -/
theorem open_first {Sk Sm So kj : Nat} (hp : Placed recCode k) (hpos : GroupPositionsSpec rt Sr) (hrows : RowsZeroSpec rt Sr cell tb sc.off) (hgs : GroupsSpec rt Sr) (halloc : RustAllocSpec rt Sr) (hre : RustReallocSpec rt Sr)
    (hmal : MallocSpec rt Sr) (hfree : FreeSpec rt Sr) (hgr : GrowVecsSpec rt Sr) (hj : JoinSpec kj rt Sr) (hadd : AddOpeningSpec rt Sr) (hSr0 : Sr + (recFrame + 16) ≤ S) (hkf : KeccakFSpec) (hlh : LeafHashSpec rt Sk)
    (hhm : HashManySpec rt Sk) (hSk : leafHashStack Sk + (recFrame + 8) ≤ S) (hmc : MemcpySpec rt Sm) (hSm : Sm + (recFrame + 8) ≤ S) (hsort : ProverX64V3Clmul.Whir.Sorts.UsizeSpec rt So) (hSo : So + (recFrame + 8) ≤ S)
    (hE : RecEntry rt S σ T pool wp' tb cell sc a W m0) (hI : RecImage S σ T pool wp' tb cell sc a m0) (htb : sc.tbs 0 = tb) (hback : L0RowsBacking m0.dmem a.data T (dom a) a.ρ (rowWordsOf a.nLanes) a.nLanes)
    (hv : a.levels[0]? = some level) (hnx : a.levels[1]? = some next) (hqs : queriesAt keccakF1600 a.levels (recStart a W) 0 = some (s, z, qs, lam))
    (h : AtQueried rt S σ T pool wp' tb cell sc a m0 σ1 own 0 level next (recStart a W) s z qs lam st.data) (hpc : st.pc = Host.addrOf (k + 3244)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ OpenedZero k rt S σ T pool wp' tb cell sc a W m0 level next z qs lam st' ∨ StageStop (recStage k) s0 st') st := by
  obtain ⟨d1, d2, d3, -⟩ := dom_facts hE
  have hl : Whir.ladder a.μ a.ρ = some a.levels := hE.pre.2.2.2.2.2.2.2.1
  obtain ⟨f6, r0, q1, q2⟩ := first_level hl hv
  obtain ⟨hmu, -, hrg, hln⟩ := ProverAsm.Model.Whir.Recursive.queriesAt_facts (show levelAt keccakF1600 a.levels (recStart a W) 0 = some (recStart a W) from rfl) hv hqs
  have hdm : s.mu + level.logInvRate = dom a := by rw [hmu, f6, r0]; rfl
  rw [hdm] at hrg hln
  have hln := hln (by omega) (by omega)
  refine (opened_joined hp hpos hrows hgs halloc hre hmal hgr hj hSr0 hkf hlh hhm hSk hmc hSm hsort hSo hE hI htb hback (List.ne_nil_of_length_pos (by omega)) (by omega) hrg h hpc hr).bind fun st1 h1 ↦ ?_
  rcases h1 with ⟨hr1, hpc1, qp, qc, hC, mS, σ2, lines, gp, rp, vp, wp, lp, sp, tp, bs, gc, rc, wc, hL, hB⟩ | h1
  · exact opened_added hp hfree hadd hSr0 hE hI htb hv hnx hqs h hC hL hB hpc1 hr1
  · exact .done _ (.inr h1)

/-- **What C10.08 promises at block `_712`** where level 0's search found a nonce. -/
theorem OpenedZero.promise (hp : Placed recCode k) (h : OpenedZero k rt S σ T pool wp' tb cell sc a W m0 level next z qs lam st) (hv : a.levels[0]? = some level) (hl : Whir.ladder a.μ a.ρ = some a.levels) :
    st.pc = Kraken.label! ".LWhirRecursiveProverWithPreparedBasis_712" ∧ ∃ s, openedAt keccakF1600 a.levels (recStart a W) 0 = some (s, z, qs, lam) ∧ ∃ σ' own, RecKept rt S σ T pool wp' tb cell sc a m0 σ' own st.data ∧ TranscriptAt own a.ps s.ps st.data ∧ TablesHeld own m0 s st.data ∧
      QueriedHeld own m0 s z qs lam next st.data ∧ ∃ ptr : BitVec 64, WordAt st.data.dmem (fr m0 224) 8 ptr.toNat ∧ Held own ptr (24 * (64 * qs.length)) ∧
        EsAt st.data.dmem ptr (qs.flatMap fun q ↦ rowLanes0 a.nLanes 64 ((stackTree a.μ a.ρ a.stack).word q)) := by
  obtain ⟨hpc, σ', own, s, h1, h2⟩ := h
  obtain ⟨sp, pb, t1, t2, t3, -⟩ := h2.base.transcript
  obtain ⟨ptr, p1, p2, p3⟩ := h2.rowsAt
  refine ⟨hpc.trans (hp.label code4367).symm, s, h1, σ', own, h2.base.kept, ⟨sp, pb, t1, t2, t3⟩, h2.base.tables, h2.queried, ptr, p1, ?_, p2⟩
  have e := h2.len
  rw [(first_level hl hv).1] at e
  exact (show 24 * (64 * qs.length) = _ from congrArg (24 * ·) e.symm) ▸ p3

end

#guard_axioms opened_added
#guard_axioms open_first
#guard_axioms OpenedZero.promise

end ProverAsm.Whir.Rec.OpenFirst
