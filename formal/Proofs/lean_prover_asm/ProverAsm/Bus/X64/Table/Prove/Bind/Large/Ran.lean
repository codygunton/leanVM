module

public import ProverAsm.Bus.X64.Table.Prove.Bind.Large.Bytes
public import ProverAsm.Bus.X64.Table.Prove.Bind.Ready
public import ProverAsm.Bus.X64.Table.Prove.Bind.State
import ProverAsm.Bus.X64.Table.Jobs.EvalsClaims
public import ProverAsm.Bus.X64.Table.Jobs.Share
import ProverAsm.Bus.X64.Table.Prove.Evals.Serial
import ProverAsm.Bus.X64.Table.Prove.Bind.Going
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Bus.X64.Kit
import ProverAsm.Bus.X64.BodyKit.Arith
import ProverAsm.Heavy

/-!
# The fold of a large table: what the job leaves

- `FoldEnds`: every vector of the lower half is folded, and the slots have the sums of a tiling's claims. `FoldRan`: the state after the job, on either path.
- `ran_of`: the one gives the other.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Bind

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Callees ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Statement.TranscriptTier (VecHdr)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- **The slots after the job**: each worker's has the sums of its claims of a tiling. -/
def SlotSums [Kraken.Labels] (c : TCall) (r : Nat) (y : FoldJob) (dm : DataMem) : Prop :=
  ∃ cs, Tiles c.T 0 (tasksN c r) cs ∧ ∀ w < c.T, y.K.I w (cs.filter (·.worker == w)) dm

/-- **The job's end**: the slots, and the lower half of the state folded. -/
def FoldEnds [Kraken.Labels] (c : TCall) (r : Nat) (y : FoldJob) (dm : DataMem) : Prop :=
  SlotSums c r y dm ∧ ∀ t < tasksN c r, ∀ u ∈ y.taskVecs t, X8At dm (y.vec u) ((foldAndMessage y.s y.state y.r y.half y.eqr.toArray y.atOne).1 u)

/-- **After the job** (4346): `IN_TASK` is set, the table's state is folded, the slots have the sums. -/
structure FoldRan [Kraken.Labels] (c : TCall) (r i : Nat) (X : State) (v : BitVec 64 × Nat) (q : BitVec 64) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (rk : E) (sp : Sponge) (bytes : List UInt8)
    (pv : VecHdr) (m : MachineData) : Prop where
  some : (m.dmem.get? (itOf c)).isSome
  held : Held c r i (rowsAt c.a r) { weighted c r i d rk with state := Option.some (foldOf c r i d rk X).1 } σ' lines P d rk sp bytes pv (clr (itOf c) m)
  kept : KeptC c (depth c.m0) σ' lines (slotsOf c q :: (P.blocks c.a.n ++ pv.block 1)) (clr (itOf c) m)
  many : 4 ≤ varAt c.a r
  active : varAt c.a r < (tabOf c.a r i d).tau
  state : (tabOf c.a r i d).state = Option.some X
  align : q.toNat % 128 = 0
  len : FW c (clr (itOf c) m) 160 (2 * (2 ^ varAt c.a r / 16) * (tabOf c.a r i d).form.width)
  count : FW c (clr (itOf c) m) 192 c.T ∧ FW c (clr (itOf c) m) 1120 c.T
  two : ∃ perf eff, perf + eff = c.T ∧ FW c (clr (itOf c) m) 480 perf ∧ FW c (clr (itOf c) m) 384 eff
  r12 : reg m .r12 = off P.tables (tableBytes * 6)
  r14 : reg m .r14 = q
  r15 : reg m .r15 = recOf P i
  slots : SlotSums c r (jobF c r i X v q P d rk) (clr (itOf c) m).dmem

end

public section

/-- Each vector of the lower half is a task's. -/
theorem pair_cover {width blocks per u : Nat} (hp : 0 < per) (hw : 0 < width) (hu : u < 2 * (blocks * width)) : ∃ t < taskCount blocks per, u ∈ pairVecs width blocks per t := by
  have hc : u % width < width := Nat.mod_lt _ hw
  have hk : u / width < 2 * blocks := by rw [Nat.div_lt_iff_lt_mul hw, Nat.mul_assoc]; exact hu
  have e : u / width * width + u % width = u := by rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  have key : ∀ b < blocks, b / per < taskCount blocks per ∧ b ∈ taskRange (b / per) blocks per := fun b hb ↦ by
    have h1 : b / per * per ≤ b := Nat.div_mul_le_self _ _
    have h2 : b < (b / per + 1) * per := by rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ b hp
    refine ⟨?_, ?_⟩
    · unfold taskCount
      rw [Nat.div_lt_iff_lt_mul hp]
      have := Nat.lt_mul_div_succ (blocks + per - 1) hp
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm] at this
      omega
    · simp only [taskRange, List.mem_range'_1]
      omega
  by_cases h : u / width < blocks
  · obtain ⟨k1, k2⟩ := key _ h
    exact ⟨_, k1, List.mem_flatMap.mpr ⟨_, k2, List.mem_flatMap.mpr ⟨u % width, List.mem_range.mpr hc, List.mem_cons.mpr (.inl e.symm)⟩⟩⟩
  · obtain ⟨k1, k2⟩ := key (u / width - blocks) (by omega)
    exact ⟨_, k1, List.mem_flatMap.mpr ⟨_, k2, List.mem_flatMap.mpr ⟨u % width, List.mem_range.mpr hc, .tail _ (List.mem_singleton.mpr (by rw [Nat.add_sub_cancel' (Nat.le_of_not_lt h)]; exact e.symm))⟩⟩⟩

section
variable [Host] {c : TCall} {k r i Sd : Nat} {X : State} {v : BitVec 64 × Nat} {q : BitVec 64} {σ' σ1 : RtState} {lines l1 : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {rk : E} {sp : Sponge} {bytes : List UInt8} {pv : VecHdr}
  {s s' : MachineData} {L : List (Nat × Nat)}

/-- **The state after the job.** -/
theorem ran_of (he : Entry c) (H : HomeC c) (h : Armed c r i X v q σ' lines P d rk sp bytes pv s) (hs : (s'.dmem.get? (itOf c)).isSome)
    (hk : KeptC c (depth c.m0) σ1 l1 (slotsOf c q :: (P.blocks c.a.n ++ pv.block 1)) (clr (itOf c) s'))
    (A : Across c L (slotsOf c q :: (P.blocks c.a.n ++ pv.block 1)) (FoldWr (jobF c r i X v q P d rk)) (clr (itOf c) s) (clr (itOf c) s')) (E : FoldEnds c r (jobF c r i X v q P d rk) (clr (itOf c) s').dmem)
    (h12 : reg s' .r12 = reg s .r12) (h14 : reg s' .r14 = reg s .r14) (h15 : reg s' .r15 = reg s .r15) (hc : heldClear L = true := by decide) (hw : clearAll L [160, 192, 1120, 480, 384] = true := by decide) :
    FoldRan c r i X v q σ1 l1 P d rk sp bytes pv s' := by
  have S := h.st.st
  have J := S.at_
  have h0 := S.kept
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := J.sizes he H
  obtain ⟨b1, -, -⟩ := fold_held he H S
  have hq0 : 0 < quarterOf c r i d := Nat.mul_pos z2 z3
  have hrows : ∀ u, (foldAndMessage (tabOf c.a r i d).form X rk (2 ^ varAt c.a r) (shrinkEqHigh d.eqr) (oneOf c r)).1 u = (foldOf c r i d rk X).1 u := fun _ ↦ rfl
  -- What the job writes, in the blocks of the tables.
  have wr : ∀ b ∈ P.blocks c.a.n ++ pv.block 1, ∀ x, InRange b.1 b.2 x → FoldWr (jobF c r i X v q P d rk) x → b = (v.1, 192 * v.2) ∧ x.toNat < v.1.toNat + 192 * (2 * quarterOf c r i d) := fun b hb x hx hw ↦ by
    rcases hw with hw | hw
    · have hw : InRange (off v.1 (192 * 0)) (192 * (2 * quarterOf c r i d)) x := by rw [Nat.mul_zero, show off v.1 0 = v.1 from BitVec.add_zero _]; exact hw
      obtain ⟨p1, -, p3⟩ := state_part he H S (by omega) hw
      exact ⟨own_eq h0 (.tail _ hb) (.tail _ b1) hx p1, by omega⟩
    · exact absurd hb fun hb ↦ (List.nodup_cons.mp (own_nodup h0)).1 (own_eq h0 (.head _) (.tail _ hb) hw hx ▸ hb)
  have hk1 := hk.sub (own' := P.blocks c.a.n ++ pv.block 1) (fun _ h ↦ .tail _ h) (List.nodup_cons.mp (own_nodup h0)).2
  have t : Touch c L P pv i (clr (itOf c) s) (clr (itOf c) s') := ⟨A.rbp, A.frame, fun b hb x hx hn ↦ A.blocks b (.tail _ hb) x hx fun hw ↦ hn (.inr ⟨v, J.buf, by obtain ⟨rfl, -⟩ := wr b hb x hx hw; exact hx⟩), A.own⟩
  have hT := (J.held.table he).1
  have hS : StateAt (clr (itOf c) s).dmem (off (recOf P i) 152) (widthOf c r i d) (rowsAt c.a r) (bufOf P i).state (Option.some X) := J.state ▸ hT.state
  rw [J.buf] at hS
  obtain ⟨⟨⟨cap, a1, a2, a3, a4, a5, a6, a7⟩, a8⟩, b2, b3, vec⟩ := hS
  have as : ∀ a b : Nat, off (off (recOf P i) a) b = off (recOf P i) (a + b) := fun a b ↦ by rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add]
  have rec_ne : (P.tables, 6 * tableBytes) ≠ (v.1, 192 * v.2) := fun e ↦ by
    have hnd := (List.nodup_cons.mp (List.nodup_append.mp (List.nodup_append.mp (own_nodup (J.held.keptC H))).1).1).1
    refine hnd (e ▸ List.mem_flatMap.mpr ⟨_, ?_, state_mem J.buf (by omega)⟩)
    have hl := (J.held.table he).2.symm ▸ J.held.lt
    rw [bufOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
    exact List.getElem_mem _
  have rs : ∀ o n, o + n ≤ tableBytes → Same (clr (itOf c) s).dmem (clr (itOf c) s').dmem (off (recOf P i) o) n := fun o n hon ↦ by
    have h1 : Same (clr (itOf c) s).dmem (clr (itOf c) s').dmem (recOf P i) tableBytes := Same.of_range fun x hx ↦ by
      have hm := tables_mem (c := c) (P := P) (pv := pv)
      have hw := (own_live (J.held.keptC H) hm).2.1
      have hi := J.held.lt
      unfold NoWrap at hw
      simp only [tableBytes] at hw hx
      have e : (recOf P i).toNat = P.tables.toNat + 224 * i := toNat_add_ofNat _ _ (by simp only [tableBytes]; omega)
      rw [inRange_iff (by rw [e]; omega), e] at hx
      have hx : InRange P.tables (6 * tableBytes) x := (inRange_iff (by simp only [tableBytes]; omega)).mpr (by simp only [tableBytes]; omega)
      exact A.blocks _ (.tail _ hm) x hx fun hw ↦ rec_ne (wr _ hm x hx hw).1
    exact h1.part o n hon
  have hx8 : ∀ u < stateVecs (widthOf c r i d) (rowsAt c.a r), X8At (clr (itOf c) s').dmem (off v.1 (192 * u)) ((foldOf c r i d rk X).1 u) := fun u hu ↦ by
    have hu4 : u < 4 * quarterOf c r i d := z4 ▸ hu
    by_cases hlo : u < 2 * quarterOf c r i d
    · obtain ⟨t, ht, hm⟩ := pair_cover (per := foldBlocks) (by decide) z3 hlo
      exact E.2 t ht u hm
    · have e : (foldOf c r i d rk X).1 u = X u := by
        have hb : 2 * blocksOf c r * widthOf c r i d = 2 * quarterOf c r i d := Nat.mul_assoc _ _ _
        show (foldAndMessage (tabOf c.a r i d).form X rk (2 ^ varAt c.a r) (shrinkEqHigh d.eqr) (oneOf c r)).1 u = _
        unfold foldAndMessage
        rw [ite_eq_right (by omega)]
        exact ite_eq_right (by show ¬ u < 2 * blocksOf c r * widthOf c r i d; omega)
      rw [e]
      refine x8At_agree (vec u hu) fun x hx ↦ ?_
      have hx : InRange (off v.1 (192 * u)) (192 * 1) x := hx
      obtain ⟨p1, p2, -⟩ := state_part he H S (by omega) hx
      exact A.blocks _ (.tail _ b1) x p1 fun hw ↦ by
        have := (wr _ b1 x p1 hw).2
        omega
  have hh : Held c r i (rowsAt c.a r) { weighted c r i d rk with state := Option.some (foldOf c r i d rk X).1 } σ1 l1 P d rk sp bytes pv (clr (itOf c) s') := by
    refine J.held.touch he H t hk1 (J.held.keptC H) (J.held.table_of he t (J.held.keptC H) (fun o k h1 h2 ↦ rs o k h1) rfl rfl rfl (hT.next.keep ?_) ?_ (ea_keep hT.weight (rs 200 24 (by decide)))) hc
    · have h1 := rs 0 56 (by decide)
      rwa [show off (recOf P i) 0 = recOf P i from BitVec.add_zero _] at h1
    · rw [J.buf]
      refine ⟨⟨⟨cap, usize_keep a1 (rs 152 8 (by decide)), ?_, ?_, a4, a5, a6, a7⟩, usize_keep a8 (rs 152 8 (by decide))⟩, b2, b3, hx8⟩
      · rw [as] at a2 ⊢
        exact usize_keep a2 (rs 160 8 (by decide))
      · rw [as] at a3 ⊢
        exact usize_keep a3 (rs 168 8 (by decide))
  have fw : ∀ {o n : Nat}, o ∈ [160, 192, 1120, 480, 384] → FW c (clr (itOf c) s) o n → FW c (clr (itOf c) s') o n := fun ho h ↦ (show StayW c (ownWrites c) L [] _ _ from ⟨A.rbp, A.frame, fun _ hb ↦ absurd hb List.not_mem_nil, A.own⟩).word hw ho h
  obtain ⟨pf, ef, e1, e2, e3⟩ := S.two
  have hl : FW c (clr (itOf c) s) 160 (BitVec.ofNat 64 (2 * (blocksOf c r * widthOf c r i d))).toNat := mem_of_allOf J.job (a := (160, BitVec.ofNat 64 (2 * (blocksOf c r * widthOf c r i d)))) (by simp [jobWs])
  rw [ofNat_word (by show 2 * quarterOf c r i d < _; omega), ← Nat.mul_assoc] at hl
  exact ⟨hs, hh, hk, J.many, J.active, J.state, S.align, fw (by simp) hl, ⟨fw (by simp) S.count.1, fw (by simp) S.count.2⟩, ⟨pf, ef, e1, fw (by simp) e2, fw (by simp) e3⟩, h12.trans S.r12, h14.trans S.r14, h15.trans S.r15, E.1⟩

end

end

#guard_axioms pair_cover
#guard_axioms ran_of

end ProverAsm.Bus.X64.Table.Prove.Bind
