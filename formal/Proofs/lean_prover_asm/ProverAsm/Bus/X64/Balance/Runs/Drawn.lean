module

public import ProverAsm.Bus.X64.Balance.RunA
public import ProverAsm.Bus.X64.Balance.Runs.Kit
import ProverAsm.Heavy

/-!
# What the cuts keep of the call at directive 776 of `leaf::prove_balance`

`run_to776` states the end of the samples as an `At2` over the entry. `drawn_body`: it gives `Body`, the part of each later cut, with the blocks of `w`, of the bytecode's columns and of the layouts' offsets held.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows
open ProverAsm.Contract.Whir (CallKept pushed)
open ProverAsm.Bus.X64.Balance.Decompose (sideBlks)
open ProverAsm.Whir.Rec.Kit

set_option linter.unusedSectionVars false

public section

theorem ne_of_apart {a b : BitVec 64} {n m : Nat} (h : Apart a n b m) (hn : 0 < n) (hm : 0 < m) : (a, n) ≠ (b, m) := by
  rintro ⟨⟩
  unfold Apart at h
  omega

theorem sideBlks_eq (a : BalanceArgs) (l : Nat) : sideBlks a l = sideBs a l := match l with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

/-- The blocks at 776, by the ghosts of `cB`. -/
@[expose] def fixOf (g : Nat → BitVec 64) : Fix := ⟨g 79, g 33, 0, fun l ↦ g (43 + 4 * l)⟩

section
variable [Host] {k : Nat} {c : Call} {g : Nat → BitVec 64} {st : MachineState} {σ' : RtState} {q : BitVec 64}

local notation "AtB" => At2 k c.m0 fsz (Quiet c.σ c.S c.a c.m0) (Hp c.σ c.m0) cB (PSm c.rt c.σ c.m0 c.a (ShQ c.a) (2 ^ c.a.L.logBytecode) 17) g st (rtRel c.σ.own)

/-- **A byte of data memory at the entry** that is not the runtime's, not below the return address and not the `ProverState`'s is as at the entry. -/
theorem cB_same (hE : AtEntry c) (hS : fsz ≤ c.S) (hA : AtB) (h30 : g 30 = psOf c.m0) (hw : NewBlk c.σ c.m0 σ' st.data (g 79) 384) (hs : ¬ scratch c.m0 c.S q) (ho : ¬ c.σ.own q) (hm : (c.m0.dmem.get? q).isSome)
    (hp : ¬ InRegions ((balancePs c.m0, 288) :: c.a.ps.heap.blocks) q) : st.data.dmem.get? q = c.m0.dmem.get? q := by
  have H := hE.home
  have hu : ¬ Unm c.m0 q := fun hu ↦ not_none_of_some hm hu
  have hfz : fsz = 2464 := rfl
  have hr := H.rsp
  refine hA.frame q fun hx ↦ ?_
  rcases hx with ⟨r, hr', b, n, hb, h1, h2⟩ | hx | hx | hx
  · simp only [cB, dirtyE, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl
    · rw [region0 hA rfl] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      rw [H.sub hS] at h1 h2
      simp only at h1 h2
      exact hs (H.stk.mpr (by omega))
    · have e : (cB.envAt k g st.data).regions[7]? = some (g 30, 240) := by
        show (cB.regions g)[7]? = _
        rw [Cut.regions_get]
        rfl
      rw [e] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      rw [h30] at h1 h2
      have hn := (H.regs _ List.mem_cons_self).1.1
      refine hp ⟨_, List.mem_cons_self, (inRange_iff hn).mpr ?_⟩
      have h1 : (psOf c.m0).toNat + 0 ≤ q.toNat := h1
      have h2 : q.toNat < (psOf c.m0).toNat + 240 := h2
      show (psOf c.m0).toNat ≤ q.toNat ∧ q.toNat < (psOf c.m0).toNat + 288
      omega
    · have e : (cB.envAt k g st.data).regions[8]? = some (g 79, 384) := by
        show (cB.regions g)[8]? = _
        rw [Cut.regions_get]
        rfl
      rw [e] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      have hn := hw.2.1
      unfold NoWrap at hn
      simp only at h1 h2
      obtain ⟨i, hi, rfl⟩ := addr_of_range (b := g 79) (a := q) (n := 384) (by omega) (by omega)
      exact (hw.2.2 i hi).1.elim ho hu
  · exact hx.elim ho hu
  · rcases hx with hx | hx | ⟨hx | hx, -⟩
    · exact ho hx
    · exact hs (Nat.lt_of_lt_of_le hx (Nat.sub_le _ _))
    · rcases hx with hx | hx | hx | (⟨h2, -⟩ | ⟨h2, -⟩) | (⟨i, hi, -⟩ | hx | hx)
      · exact hs hx
      · exact ho hx
      · exact hu hx
      · exact absurd h2 (by decide)
      · exact absurd h2 (by decide)
      · exact absurd hi (Nat.not_lt_zero _)
      · exact ho hx
      · exact hu hx
    · exact hp hx
  · exact hu hx

/-- **A word of the frame** at 776, by the template's. -/
theorem cB_word (hA : AtB) {o : Nat} {v : Sym} (h : hasWord cB cB.S 0 (o + 8) v = true) : WordAt st.data.dmem (bf c.m0 o) 8 (v.eval (cB.envAt k g st.data)).toNat := by
  have := leaf_word (A := cB) (g := g) hA.m h (region0 (d := st.data) hA rfl)
  rwa [show rspOf c.m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 (o + 8) = bf c.m0 o by
    unfold bf
    rw [BitVec.ofNat_add]
    generalize BitVec.ofNat 64 o = y
    generalize rspOf c.m0 = x
    show x - 2464#64 + (y + 8#64) = x - 2456#64 + y
    bv_omega] at this

/-- **The held blocks at 776 that are new since the entry**: live, each in memory that was not in use, no two of them one. -/
theorem drawn_new (hL : LysAt c.rt c.σ c.m0 c.a (2 ^ c.a.L.logBytecode) 3 σ' g st.data) (hw : (g 79, 384) ∈ σ'.live) (hn : NewBlk c.σ c.m0 σ' st.data (g 79) 384) (ha : WApart c.a g) :
    (∀ b ∈ (fixOf g).blocks0 c.a, b ∈ σ'.live ∧ NewBlk c.σ c.m0 σ' st.data b.1 b.2 ∧ 0 < b.2) ∧ ((fixOf g).blocks0 c.a).Nodup := by
  obtain ⟨-, -, -, -, -, -, -, -, h33, n33, hl⟩ := hL
  have lay : ∀ l < 3, (sideBs c.a l).length ≠ 0 → ((g (43 + 4 * l), 8 * (sideBs c.a l).length) ∈ σ'.live ∧ LayApart c.a g l) ∧ NewBlk c.σ c.m0 σ' st.data (g (43 + 4 * l)) (8 * (sideBs c.a l).length) := fun l h3 h0 ↦
    (hl l h3).2.2.2.2.resolve_left fun h ↦ h0 (by rw [h]; rfl)
  refine ⟨fun b hb ↦ ?_, ?_⟩
  · simp only [Fix.blocks0, fixOf, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap, List.mem_range] at hb
    rcases hb with (rfl | rfl) | ⟨l, h3, hb⟩
    · exact ⟨hw, hn, Nat.succ_pos _⟩
    · exact ⟨h33, n33, Nat.succ_pos _⟩
    · unfold vb at hb
      split at hb
      · cases hb
      · rename_i h0
        obtain rfl := List.mem_singleton.mp hb
        simp only [sideBlks_eq] at h0 ⊢
        exact ⟨(lay l h3 h0).1.1, (lay l h3 h0).2, by omega⟩
  · have ne0 : ∀ l < 3, (sideBs c.a l).length ≠ 0 → (g 79, 384) ≠ (g (43 + 4 * l), 8 * (sideBs c.a l).length) ∧ (g 33, 256) ≠ (g (43 + 4 * l), 8 * (sideBs c.a l).length) := fun l h3 h0 ↦
      ⟨(ne_of_apart (ha.2 l h3 fun h ↦ h0 (by rw [h]; rfl)) (by omega) (by decide)).symm, ne_of_apart (lay l h3 h0).1.2.1 (by decide) (by omega)⟩
    have ne1 : ∀ l < 3, ∀ j < l, (sideBs c.a j).length ≠ 0 → (sideBs c.a l).length ≠ 0 → (g (43 + 4 * j), 8 * (sideBs c.a j).length) ≠ (g (43 + 4 * l), 8 * (sideBs c.a l).length) := fun l h3 j hj h0 h1 ↦
      ne_of_apart ((lay l h3 h1).1.2.2 j hj fun h ↦ h0 (by rw [h]; rfl)) (by omega) (by omega)
    have h2 : ((g 79, 384) : BitVec 64 × Nat) ≠ (g 33, 256) := fun h ↦ absurd (show (384 : Nat) = 256 from congrArg Prod.snd h) (by decide)
    have a0 := ne0 0 (by decide)
    have a1 := ne0 1 (by decide)
    have a2 := ne0 2 (by decide)
    have b1 := ne1 1 (by decide) 0 (by decide)
    have b2 := ne1 2 (by decide) 0 (by decide)
    have b3 := ne1 2 (by decide) 1 (by decide)
    simp only [Fix.blocks0, fixOf, sideBlks_eq, show List.range 3 = [0, 1, 2] from rfl, List.flatMap_cons, List.flatMap_nil, List.append_nil, vb]
    generalize (sideBs c.a 0).length = n0 at *
    generalize (sideBs c.a 1).length = n1 at *
    generalize (sideBs c.a 2).length = n2 at *
    by_cases h0 : n0 = 0 <;> by_cases h1 : n1 = 0 <;> by_cases h3 : n2 = 0 <;> simp only [h0, h1, h3, ite_true, ite_false, List.nil_append, List.append_nil, List.cons_append] <;>
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true] <;>
      exact (by tauto)

/-- **What each later cut keeps, at 776.** -/
theorem drawn_body (hE : AtEntry c) (hS : fsz ≤ c.S) (hA : AtB) (hP : PSb c.rt c.σ c.m0 c.a (ShQ c.a) (2 ^ c.a.L.logBytecode) σ' g st.data) :
    Body c σ' c.sc.lines (c.a.ps.heap.blocks ++ (fixOf g).blocks0 c.a) 0 st.data := by
  have H := hE.home
  have hI := hE.call.inputs
  obtain ⟨hL, hk, hw, hn, ha, -, -⟩ := hP
  obtain ⟨hnew, hnd⟩ := drawn_new hL hw hn ha
  have hrt := hL.2.2.2.2.2.2.2.1
  have h30 : g 30 = psOf c.m0 := g30_eq hI.toBalanceEntry hL.2.1
  have hr := H.rsp
  have hS8 : 2464 ≤ c.S := hS
  have same : ∀ q, ¬ scratch c.m0 c.S q → ¬ c.σ.own q → (c.m0.dmem.get? q).isSome → ¬ InRegions ((balancePs c.m0, 288) :: c.a.ps.heap.blocks) q → st.data.dmem.get? q = c.m0.dmem.get? q :=
    fun q h1 h2 h3 h4 ↦ cB_same hE hS hA h30 hn h1 h2 h3 h4
  have la0 := H.rt.2.2.1
  have mem0 : ∀ b ∈ c.σ.live, 0 < b.2 := fun b hb ↦ (la0.2.2 b hb).2.2.2.2.1
  -- A new block is none of the entry's.
  have fresh : ∀ b ∈ (fixOf g).blocks0 c.a, b ∉ c.σ.live := fun b hb hl ↦ by
    obtain ⟨-, h1, h2⟩ := hnew b hb
    have hm := live_byte la0 hl (q := b.1 + BitVec.ofNat 64 0) (inRange_lt' h2)
    exact (h1.2.2 0 h2).1.elim hm.2 fun hu ↦ not_none_of_some hm.1 hu
  have src : ∀ b ∈ (fixOf g).blocks0 c.a, ∀ q, InRange b.1 b.2 q → RtMem c.σ c.T c.sc.lines c.m0.dmem q ∨ InRegions c.a.ps.heap.blocks q := fun b hb q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
    exact ((hnew b hb).2.1.2.2 i hi).1.elim (fun h ↦ .inl (.inl h)) fun h ↦ .inl (.inr (.inl h))
  have ret : ∀ q, (rspOf c.m0).toNat ≤ q.toNat ∧ q.toNat < (rspOf c.m0).toNat + 8 → st.data.dmem.get? q = c.m0.dmem.get? q := fun q hq ↦ by
    have hs : scratchRet c.m0 c.S q := H.stkR.mpr (by omega)
    exact same q (fun h ↦ by have := H.stk.mp h; omega) (fun h ↦ (H.stk_rt hs).2 (.inl h)) (H.stk_rt hs).1 (H.stk_blocks hs)
  have pool : ∀ q, PoolByte c.σ c.T c.pool c.wp c.cell c.sc c.m0 q → (c.m0.dmem.get? q).isSome → st.data.dmem.get? q = c.m0.dmem.get? q := fun q hq hm ↦ by
    obtain ⟨h1, h2, h3⟩ := H.poolByte hq
    exact same q (fun h ↦ h1 (stk_ret H h)) (fun h ↦ h2 (.inl h)) hm h3
  have harr : ∀ q, 2 ≤ c.T → InRange c.wp (workerBytes * c.T) q → st.data.dmem.get? q = c.m0.dmem.get? q := fun q hT hq ↦
    have hd : DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q := .inl ⟨hT, .inr (.inl hq)⟩
    pool q (.inl hd) (PoolReady.reads_mapped H.ready (.inl hd))
  have hready : PoolReady σ' c.T c.pool c.wp c.cell c.sc st.data.dmem := by
    refine PoolReady.of_agree_lines H.ready hrt.threads hrt.2.1.1 (fun i hi q hq ↦ ?_) (fun q hq hm ↦ ?_) (fun _ _ _ hb ↦ hk.1 _ hb) (fun b hb _ ↦ hk.1 b hb) (fun q _ ho ↦ hrt.2.2 q ho) (fun b hb ↦ ?_) fun q hq ↦ ?_
    · obtain ⟨hm, ho⟩ := PoolReady.tlsByte H.ready hi (.inr hq)
      exact hA.kept.getRt ho hm
    · exact pool q (hq.imp_right .inr) hm
    · refine (Classical.em (b ∈ c.σ.live)).imp id fun h0 i hi q hq hx ↦ ?_
      obtain ⟨hm, ho⟩ := PoolReady.tlsByte H.ready hi hq
      exact (hk.2.2.2 b hb h0 q hx).elim ho fun hu ↦ not_none_of_some hm hu
    · obtain ⟨i, h0, hi, hq'⟩ := hq
      exact pool q (.inr (.inl (.inl ⟨i, hi, .inr hq'⟩))) (PoolReady.tlsByte H.ready hi (.inr (.inl hq'))).1
  have hmem : ∀ b ∈ c.a.ps.heap.blocks ++ (fixOf g).blocks0 c.a, b ∈ σ'.live := fun b hb ↦ (List.mem_append.mp hb).elim (fun hb ↦ hk.1 b (H.live b hb)) fun hb ↦ (hnew b hb).1
  have hnd1 : c.a.ps.heap.blocks.Nodup := by
    have hp := (List.pairwise_append.mp hI.regions.2).1
    have hp := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).2).2
    exact List.Pairwise.imp_of_mem (fun {a b} ha hb h ↦ ne_of_apart (a := a.1) (n := a.2) (b := b.1) (m := b.2) h (mem0 a (H.live a ha)) (mem0 b (H.live b hb))) hp
  have hnodup : (c.a.ps.heap.blocks ++ (fixOf g).blocks0 c.a).Nodup := List.nodup_append.mpr ⟨hnd1, hnd, fun b hb b' hb' e ↦ fresh b' hb' (e ▸ H.live b hb)⟩
  have hline : ∀ b ∈ c.sc.blocks c.T, 0 < b.2 → b ∈ c.σ.live ∧ InRegions (c.sc.regions c.T) b.1 := fun b hb h0 ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
    have hi := List.mem_range.mp hi
    have hp : 0 < (c.sc.lines i).2 := by
      unfold lineBlock lineBytes at h0
      simp only at h0
      omega
    exact ⟨(H.ready.1.2.2.2.1 i hi).2.1 hp, line_region hi (inRange_self h0)⟩
  refine ⟨{
    rsp := ?_
    df := hL.1
    saved := ?_
    ret := ?_
    run := ⟨[], fun _ h ↦ absurd h List.not_mem_nil, ⟨⟨hrt.1, hrt.2.1.1, hrt.2.1.2.1⟩, fun b hb _ _ ↦ hk.1 b hb, hready, fun q hq ↦ .inl ((ProverX64V3Clmul.Runtime.poolMem_congr (fun q hq' ↦ harr q hq.1 hq') q).mp hq),
      fun i hi q hq ↦ .inl (.inr (.inr ⟨i, hi, hq⟩)), fun b hb h0 q hq ↦ .inl ((hk.2.2.2 b hb h0 q hq).imp id .inl), fun q hq ↦ (hrt.2.2 q hq).imp id .inl, hrt.threads⟩,
      fun q hq hm ↦ hA.kept.getRt (fun h ↦ hq (.inl (.inl h))) hm⟩
    inTask := H.task0.of_agree fun i hi ↦ ?_
    mem := fun q hq ↦ ?_
    old := fun b hb hl ↦ (List.mem_append.mp hb).imp id fun hb ↦ absurd hl (fresh b hb)
    offLines := fun b hb hb' ↦ ?_
    own := ownOk_of H hrt.2.1.1 hmem hnodup fun b hb ↦ (List.mem_append.mp hb).elim (fun hb q hq ↦ .inr ⟨b, hb, hq⟩) (src b) }, hk.2.2.1⟩
  · rw [show rspOf st.data = _ from hA.m.regs .rsp _ rfl]
    show (cB.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq (region0 hA rfl)]
    generalize rspOf c.m0 = x
    show x - BitVec.ofNat 64 2464 + BitVec.ofInt 64 8 = x - BitVec.ofNat 64 2456
    bv_omega
  · intro r hr'
    have key : ∀ (o : Nat) (x : Reg64), hasWord cB cB.S 0 (o + 8) (.var x.idx) = true → WordAt st.data.dmem (bf c.m0 o) 8 (reg c.m0 x).toNat := fun o x h ↦ by
      have := cB_word hA h
      rwa [show (Sym.var x.idx).eval (cB.envAt k g st.data) = reg c.m0 x from hA.fixed.regs x] at this
    have e : ∀ (o n : Nat), o + n = 2456 → bf c.m0 o = rspOf c.m0 - BitVec.ofNat 64 n := fun o n h ↦ by
      unfold bf
      rw [show 2456#64 = BitVec.ofNat 64 o + BitVec.ofNat 64 n by rw [← BitVec.ofNat_add, h]]
      generalize BitVec.ofNat 64 o = y
      generalize BitVec.ofNat 64 n = z
      generalize rspOf c.m0 = x
      bv_omega
    simp only [pushed, List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact e 2408 48 rfl ▸ key 2408 .rbx (by decide +kernel)
    · exact e 2416 40 rfl ▸ key 2416 .r12 (by decide +kernel)
    · exact e 2424 32 rfl ▸ key 2424 .r13 (by decide +kernel)
    · exact e 2432 24 rfl ▸ key 2432 .r14 (by decide +kernel)
    · exact e 2440 16 rfl ▸ key 2440 .r15 (by decide +kernel)
    · exact e 2448 8 rfl ▸ key 2448 .rbp (by decide +kernel)
  · unfold retOf
    show Int64.ofBitVec (BitVec.ofInt 64 ((Mem.loadInt st.data.dmem (rspOf c.m0) 8).getD 0)) = Int64.ofBitVec (BitVec.ofInt 64 ((Mem.loadInt c.m0.dmem (rspOf c.m0) 8).getD 0))
    rw [loadInt_congr fun i hi ↦ ret _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega)]
  · obtain rfl : i = 0 := by omega
    rw [show c.tb + addrOf inTaskDtpoffLabel + BitVec.ofNat 64 0 = c.tb + addrOf inTaskDtpoffLabel from BitVec.add_zero _]
    exact same _ (fun h ↦ H.taskOff.1 (stk_ret H h)) H.taskOwn H.taskMap H.task_blocks
  · refine same q (fun h ↦ hq (.inl (.inl h))) (fun h ↦ hq (.inl (.inr (.inl h)))) ?_ fun h ↦ hq (.inr (.inr h))
    by_contra h
    exact hq (.inl (.inr (.inr (.inl (by simpa using h)))))
  · have h0 : 0 < b.2 := (hrt.2.1.1.2.2 b (hmem b hb)).2.2.2.2.1
    obtain ⟨h1, h2⟩ := hline b hb' h0
    exact (List.mem_append.mp hb).elim (fun hb ↦ H.scr _ h2 ⟨b, List.mem_cons_of_mem _ hb, inRange_self h0⟩) fun hb ↦ fresh b hb h1

#guard_axioms drawn_body

end

end

end ProverAsm.Bus.X64.Balance.CutState
