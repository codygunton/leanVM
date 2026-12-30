module

public import ProverX64V3Clmul.Execute.ExecOnce.TopoKnown
public import ProverX64V3Clmul.Execute.ExecOnce.PartsShared
public import ProverAsm.Contract.Commit.MerkleComposes
import ProverAsm.Runtime.X64.FinishGrowAlloc
import ProverAsm.Heavy

/-!
# `execute_once` after `Plan::new`'s dispatch, from an entry that has its `TOPOLOGY` (x86-64)

The dispatch at 244 can detect `TOPOLOGY`. The rest of the function must keep its number of threads, but the walk's facts speak of the entry's memory, where
it was not detected. `TOPOLOGY` is the shared runtime's own memory, and no fact of the walk reads such bytes of the entry. So the state at 381 is also a
state of the call from the entry `m` with the 24 bytes that the dispatch left (`atTopo`), at the shared memory that has these bytes (`withTopo`):

- `ExecuteOncePre.sinceTopo`: the walk to 381 can take the names `sinceTopo`;
- `plan_restart`: `ExecuteOncePre`, `PlanDone` and `PlanParts` of that call. From there `topology_of_rtAt` gives `TopologyAt` at each point.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement (Input)
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverAsm.Model.End ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.Execute (RHint)
open ProverAsm.Contract.Commit.Merkle (patch get?_patch)
open ProverX64V3Clmul.Shim (WitnessIn)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob (PartHdr)

@[expose] public section

/-- **The entry `m` with the `TOPOLOGY` of `d`.** -/
noncomputable def atTopo [Kraken.Labels] (m : MachineData) (d : DataMem) : MachineData :=
  { m with dmem := patch m.dmem d (InRange (addrOf topologyLabel) 24) }

/-- The call `c` at the runtime `rt` and the entry memory `e`. -/
def Call.restart (c : Call) (rt : Runtime) (e : DataMem) : Call := { c with rt := rt, m0 := { c.m0 with dmem := e } }

/-- **`e` is the entry's memory but for the runtime's bytes**, with the same data memory. -/
structure SameEntry (c : Call) (e : DataMem) : Prop where
  map : ∀ q, (e.get? q).isSome = (c.m0.dmem.get? q).isSome
  same : ∀ q, ¬ c.σ.own q → e.get? q = c.m0.dmem.get? q

end

public section

/-! ## The precondition -/

section
variable [Kraken.Labels] {V V' : ExecVocab} {Z : BitVec 64 → Prop} {σ0 σ : RtState} {m0 m : MachineData} {PR : ProgramRepr}
  {rt : Runtime} {S : Nat} {H : BitVec 64 → Prop} {x : Input} {program : ProverAsm.Model.Shim.Program}
  {bl : List HeapBlock} {seg : Bool} {e d : DataMem}

omit [Kraken.Labels] in
/-- Two bytes that are both there or both not. -/
theorem none_of_some {a b : Option UInt8} (h : a.isSome = b.isSome) : a.isNone = b.isNone := by
  rw [← Option.not_isSome, ← Option.not_isSome, h]

/-- **The precondition in a memory that differs in the shared memory only**, where the shared state holds. -/
theorem _root_.ProverAsm.Contract.Prove.EntryImage.ExecuteOncePre.change (h : ExecuteOncePre V Z σ0 m0 PR rt S σ H x program bl seg m) (hS : V'.Sh.At σ e H)
    (hm : ∀ q, (e.get? q).isSome = (m.dmem.get? q).isSome) (hs : ∀ q, ¬ H q → e.get? q = m.dmem.get? q) :
    ExecuteOncePre V' Z σ0 m0 PR rt S σ H x program bl seg { m with dmem := e } := by
  have obj : ∀ {o : Region}, o ∈ onceWr m ++ onceRd m → ∀ i < o.2, e.get? (o.1 + BitVec.ofNat 64 i) = m.dmem.get? (o.1 + BitVec.ofNat 64 i) :=
    fun ho i hi ↦ hs _ fun hH ↦ (h.shared.2 _ (.inl hH)).2 _ ho (inRange_add hi)
  have mapped : ∀ {a : BitVec 64} {n : Nat}, Mapped m.dmem a n → Mapped e a n := fun ha i hi ↦ by rw [hm]; exact ha i hi
  have blk : ∀ {b : HeapBlock}, ¬ Meets H b → ∀ i < b.2, e.get? (b.1 + BitVec.ofNat 64 i) = m.dmem.get? (b.1 + BitVec.ofNat 64 i) :=
    fun hb i hi ↦ hs _ fun hH ↦ hb ⟨_, hH, inRange_add hi⟩
  have field : ∀ {a : BitVec 64} {n k : Nat}, (a, n) ∈ onceWr m ++ onceRd m → 8 * k + 8 ≤ n → fieldOf e a k = fieldOf m.dmem a k := fun ho hk ↦
    wordOf_congr fun i hi ↦ by
      rw [ProverAsm.Runtime.add_ofNat_add_ofNat]
      exact obj ho _ (by dsimp only; omega)
  have hvec : (reg m .r9, 24) ∈ onceWr m ++ onceRd m := by simp [onceWr]
  have hbuf : onceBuf { m with dmem := e } = onceBuf m := by
    show vecBlock 200 (fieldOf e (reg m .r9) 0) (fieldOf e (reg m .r9) 1) = _
    rw [field hvec (by decide), field hvec (by decide)]
    rfl
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.rt
  obtain ⟨hbl, wbl, hw, hw'⟩ := h.inputs
  have hw2 : WitnessIn PR e (reg m .rdx).toNat program.decoded.witness wbl := fun d' hd ↦
    hw d' fun b hb i hi ↦ (hd b hb i hi).trans (blk (hw' b hb).2.1 i hi)
  exact
    { rt := ⟨⟨h1.1, h1.2.1, mapped h1.2.2⟩, rt.inv_frame σ m.dmem e h2 fun p hp ↦ hs p fun hH ↦ (V.Sh.off h.shared.1 p hH).2.1 hp,
        ⟨h3.1, h3.2.1, fun b hb ↦ ⟨mapped (h3.2.2 b hb).1, (h3.2.2 b hb).2⟩⟩, h4,
        ⟨fun l hl ↦ ⟨(h5.1 l hl).1.of_agree fun i hi ↦ hs _ fun hH ↦ (V.Sh.off h.shared.1 _ hH).2.2 l hl i hi (by unfold InRange; simp),
          (h5.1 l hl).2⟩, h5.2⟩, h6⟩
      df := h.df
      align := h.align
      prog := ProgramRepr.programAt_copy h.prog (obj (o := (reg m .rsi, 216)) (by simp [onceRd])) fun b hb ↦ blk (hbl b hb)
      blLive := h.blLive
      blOff := by rw [hbuf]; exact h.blOff
      slice := hw2 e fun _ _ _ _ ↦ rfl
      len := h.len
      pub := fun j hj ↦ (field (n := 48) (by simp [onceRd]) (by omega)).trans (h.pub j hj)
      len0 := (field hvec (by decide)).trans h.len0
      cap := by
        show 200 * fieldOf e (reg m .r9) 0 < _
        rw [field hvec (by decide)]
        exact h.cap
      ptr := by
        show BitVec.ofNat 64 (fieldOf e (reg m .r9) 1) ≠ 0 ∧ (BitVec.ofNat 64 (fieldOf e (reg m .r9) 1)).toNat % 8 = 0
        rw [field hvec (by decide)]
        exact h.ptr
      buf := by rw [hbuf]; exact h.buf
      flag := h.flag.of_agree (obj (o := (rspOf m + 8#64, 1)) (by simp [onceWr]))
      objs := fun o ho ↦ ⟨mapped (h.objs o ho).1, (h.objs o ho).2⟩
      apart := h.apart
      apartRd := h.apartRd
      got := h.got
      progGot := h.progGot
      shared := ⟨hS, h.shared.2⟩
      inputs := ⟨hbl, wbl, hw2, fun b hb ↦ ⟨(hw' b hb).1, (hw' b hb).2.1, fun i hi ↦
        ⟨((hw' b hb).2.2 i hi).1, fun ⟨o, ho, hx⟩ ↦
          ((hw' b hb).2.2 i hi).2 ⟨o, by rw [hbuf] at ho; exact ho, hx⟩⟩⟩⟩
      run := ⟨⟨⟨h.run.1.own, h.run.1.live, fun q hq ↦ h.run.1.gone q (by rw [← none_of_some (hm q)]; exact hq),
        fun q hq ↦ (hs q fun hH ↦ hq (h.held q (.inl hH))).trans (h.run.1.same q hq)⟩,
        fun p hp hn ↦ by
          show (e.get? p).isNone
          rw [none_of_some (hm p)]
          exact h.run.1.hole p hp hn⟩, h.run.2⟩
      reads := h.reads
      held := h.held
      notSrc := h.notSrc }

/-- **The names from the entry to the dispatch** hold at the entry. -/
theorem _root_.ProverAsm.Contract.Prove.EntryImage.ExecuteOncePre.sinceTopo {K : BitVec 64 → Prop} (h : ExecuteOncePre V Z σ0 m0 PR rt S σ H x program bl seg m)
    (hK : ∀ q, K q → H q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q) :
    ExecuteOncePre (V.sinceTopo K m.dmem) Z σ0 m0 PR rt S σ H x program bl seg m :=
  h.change (e := m.dmem) ⟨h.shared.1, fun _ _ _ ↦ rfl, hK⟩ (fun _ ↦ rfl) fun _ _ ↦ rfl

end

/-! ## The state at the dispatch's end -/

section
variable {c : Call} {rt' : Runtime} {e : DataMem} {bl : List Region} {M : DataMem → Prop} {q a : BitVec 64} {n : Nat}

theorem keptRel_source {rel : Option (BitVec 64 → Prop)} {d d0 d' : DataMem} (h : KeptRel rel d d') (hm : ∀ q, (d0.get? q).isSome = (d.get? q).isSome) :
    KeptRel rel d0 d' := by
  cases rel with
  | none => exact fun p hp ↦ h p (by rw [← hm]; exact hp)
  | some R => exact fun p hR hp ↦ h p hR (by rw [← hm]; exact hp)

theorem SameEntry.unm (h : SameEntry c e) : (e.get? q).isNone = (c.m0.dmem.get? q).isNone := none_of_some (h.map q)

theorem SameEntry.area (h : SameEntry c e) : (c.restart rt' e).fr.Area a n ↔ c.fr.Area a n :=
  ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨fun i hi ↦ by rw [← h.map]; exact h1 i hi, h2, h3, h4⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨fun i hi ↦ by
      show (e.get? _).isSome
      rw [h.map]
      exact h1 i hi, h2, h3, h4⟩⟩

theorem SameEntry.heldM (h : SameEntry c e) (hM : HeldM c bl M) : HeldM (c.restart rt' e) bl M := fun d d' hd ↦
  hM d d' fun a ha ↦ hd a (ha.imp_right fun ⟨b, n, h1, h2⟩ ↦ ⟨b, n, h.area.2 h1, h2⟩)

variable [Host] {k nc : Nat} {hs : List (Nat × List RHint)} {D : BitVec 64 → Prop} {g : Nat → BitVec 64} {st : MachineState} {σ' : RtState}

theorem SameEntry.rtNow {d : MachineData} (h : SameEntry c e) (hr : c.fr.RtNow σ' bl d) (ht : RtAt rt' σ' d.dmem) : (c.restart rt' e).fr.RtNow σ' bl d where
  at' := ht
  own p hp := (hr.own p hp).imp_right fun hu ↦ by
    show (e.get? p).isNone
    rw [h.unm]
    exact hu
  live := hr.live
  handed b hb := by
    obtain ⟨h1, h2, h3⟩ := hr.handed b hb
    refine ⟨h1, h2, fun i hi ↦ ⟨(h3 i hi).1.imp_right (.imp_left fun hu ↦ ?_), (h3 i hi).2⟩⟩
    show (e.get? _).isNone
    rw [h.unm]
    exact hu
  hole p hp hn := hr.hole p hp (by rw [← h.unm]; exact hn)
  threads := hr.threads

/-- **`PlanDone` from the changed entry.** `hret`: the return slot is none of the runtime's. -/
theorem SameEntry.planDone (h : SameEntry c e) (hret : ∀ q, InRange (rspOf c.m0) 8 q → ¬ c.σ.own q) (hP : PlanDone k c nc hs M D bl g st)
    (ht : ∀ σ', RtAt c.rt σ' st.data.dmem → RtAt rt' σ' st.data.dmem) : PlanDone k (c.restart rt' e) nc hs M D bl g st where
  at' := by
    have hA := hP.at'
    obtain ⟨σ', hr⟩ := hA.p.rt
    have unm : ∀ q, Unm (c.restart rt' e).m0 q ↔ Unm c.m0 q := fun q ↦ by
      show (e.get? q).isNone ↔ (c.m0.dmem.get? q).isNone
      rw [h.unm]
    exact
      { pc := hA.pc
        fixed := ⟨hA.fixed.regs, hA.fixed.ret.trans (ProverAsm.Runtime.X64.FinishGrow.word_congr fun q hq ↦ h.same q (hret q hq)).symm, hA.fixed.base⟩
        wf := hA.wf
        m := hA.m
        kept := keptRel_source hA.kept h.map
        frame := fun q hq ↦ by
          have hq' : ¬ c.σ.own q := fun ho ↦ hq (.inr (.inr (.inl (.inl ho))))
          refine (hA.frame q fun hx ↦ hq ?_).trans (h.same q hq').symm
          exact hx.imp_right (.imp (.imp_left (.imp_right (unm q).2)) (.imp_right (unm q).2))
        outer := hA.outer
        born := fun r hr b n hb i hi ↦ (hA.born r hr b n hb i hi).imp_right fun hx ↦ by
          have := (unm _).2 (Option.isNone_iff_eq_none.mpr hx)
          exact Option.isNone_iff_eq_none.mp this
        p := ⟨hA.p.df, hA.p.ghosts, ⟨σ', h.rtNow hr (ht σ' hr.at')⟩, hA.p.mem⟩ }
  hints := hP.hints
  parts := hP.parts
  buf := hP.buf
  held := h.heldM hP.held
  cap := hP.cap

theorem SameEntry.planParts {R : BitVec 64 → Prop} {E : List Region} {F : DataMem → Prop} {ph : Nat → PartHdr} (h : SameEntry c e)
    (hx : PlanParts R c nc hs M D bl g E F ph) : PlanParts R (c.restart rt' e) nc hs M D bl g E F ph :=
  ⟨hx.perm, hx.nodup, h.heldM hx.rest, hx.mem, fun a n ha ↦ hx.area a n (h.area.1 ha)⟩

end

/-! ## The restart -/

section
variable [Host] {tb cell : BitVec 64} {off : Nat} {σs : RtState} {ms : MachineData} {Z : BitVec 64 → Prop} {σ0 σ : RtState} {m0 m : MachineData}
  {PR : ProgramRepr} {rt : Runtime} {S : Nat} {H : BitVec 64 → Prop} {x : Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {seg : Bool}
  {k nc T n : Nat} {hs : List (Nat × List RHint)} {M F : DataMem → Prop} {D R K : BitVec 64 → Prop} {bl' E : List Region} {g : Nat → BitVec 64}
  {ph : Nat → PartHdr} {st : MachineState}

/-- **The state at 381 from the entry with the dispatch's `TOPOLOGY`**: the precondition, `PlanDone` and `PlanParts` of the call from `atTopo m d`, `d` the
memory at 381, at the shared memory that has these bytes. -/
theorem plan_restart (h : ExecuteOncePre (readyVocab tb cell off σs ms) Z σ0 m0 PR rt (S + frameSize) σ H x program bl seg m)
    (hI : ImageHere proveImage n σ tb off m) (hK : ∀ q, K q → H q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q)
    (hP : PlanDone k (onceCall ((readyVocab tb cell off σs ms).sinceTopo K m.dmem) rt S σ H program m) nc hs M D bl' g st)
    (hx : PlanParts R (onceCall ((readyVocab tb cell off σs ms).sinceTopo K m.dmem) rt S σ H program m) nc hs M D bl' g E F ph)
    (hT : T < 2 ^ 64) (ht : TopologyAt T st.data.dmem) :
    let V := (readyVocab tb cell off σs ms).withTopo K (atTopo m st.data.dmem).dmem
    let m' := atTopo m st.data.dmem
    ExecuteOncePre V Z σ0 m0 PR rt (S + frameSize) σ H x program bl seg m' ∧ TopologyAt T m'.dmem ∧
      PlanDone k (onceCall V rt S σ H program m') nc hs M D bl' g st ∧ PlanParts R (onceCall V rt S σ H program m') nc hs M D bl' g E F ph := by
  intro V m'
  classical
  have hget : ∀ q, m'.dmem.get? q = if InRange (addrOf topologyLabel) 24 q then st.data.dmem.get? q else m.dmem.get? q := fun q ↦ by
    refine (get?_patch _ _ _ q).trans ?_
    split <;> rfl
  have hin : TopoIs st.data.dmem m'.dmem := fun q hq ↦ (hget q).trans (ite_eq_left hq)
  have hout : SameOutside m.dmem m'.dmem (InRange (addrOf topologyLabel) 24) := fun q hq ↦ (hget q).trans (ite_eq_right hq)
  have htop : ∀ q, InRange (addrOf topologyLabel) 24 q → H q := (readyVocab tb cell off σs ms).topology h.shared.1
  -- the shared memory at 381
  obtain ⟨σ', hr⟩ := hP.at'.p.rt
  obtain ⟨⟨r, H', e, rfl, -, -, ⟨h3, -⟩, h5⟩, -⟩ := id hr.at'
  have hag : ∀ q, InRange (addrOf topologyLabel) 24 q → st.data.dmem.get? q = e.get? q := fun q hq ↦
    h5 q (.inr (.inl (.inl ((readyVocab tb cell off σs ms).topology h3.1 q hq))))
  have hsince : TopoSince m.dmem m'.dmem := fun hc q hq ↦ ((hin q hq).trans (hag q hq)).trans (h3.2.1 hc q hq)
  have hm : ∀ q, (m'.dmem.get? q).isSome = (m.dmem.get? q).isSome := fun q ↦ by
    by_cases hq : InRange (addrOf topologyLabel) 24 q
    · have h1 : (m'.dmem.get? q).isSome = true := by
        rw [hin q hq, hag q hq]
        exact ((readyVocab tb cell off σs ms).Sh.off h3.1 q ((readyVocab tb cell off σs ms).topology h3.1 q hq)).1
      rw [h1, ((readyVocab tb cell off σs ms).Sh.off h.shared.1 q (htop q hq)).1]
    · rw [hout q hq]
  have ht' : TopologyAt T m'.dmem := topoIs_at hin ht
  have hsh : V.Sh.At σ m'.dmem H := readyVocab_topo (h.sinceTopo hK).shared.1 hI h.rt.2.2.1 hm hout hsince hT ht'
  have hpre : ExecuteOncePre V Z σ0 m0 PR rt (S + frameSize) σ H x program bl seg m' := h.change hsh hm fun q hq ↦ hout q fun hx ↦ hq (htop q hx)
  -- the call from there is the walk's call at another memory of its entry
  have hcall : onceCall V rt S σ H program m' = (onceCall ((readyVocab tb cell off σs ms).sinceTopo K m.dmem) rt S σ H program m).restart
      (plainRt rt V.Sh) m'.dmem := rfl
  have hsame : SameEntry (onceCall ((readyVocab tb cell off σs ms).sinceTopo K m.dmem) rt S σ H program m) m'.dmem :=
    ⟨hm, fun q hq ↦ hout q fun hx ↦ hq (.inr (.inl (.inl (htop q hx))))⟩
  rw [hcall]
  refine ⟨hpre, ht', hsame.planDone (fun q hq ho ↦ ?_) hP fun σ' hr' ↦ rtAt_known hr' fun _ _ _ h1 h2 ↦
    ⟨h1.1, fun p hp ↦ (h2 p hp).trans (hin p hp).symm, h1.2.2⟩, hsame.planParts hx⟩
  -- the return slot
  have hq : InRange (rspOf m) 8 q := hq
  have hsc : scratchRet m (S + frameSize) q := by
    obtain ⟨s1, s2, -⟩ := h.rt.1
    unfold scratchRet InRange at *
    unfold frameSize at *
    bv_omega
  exact ho.elim (h.rt.2.2.2.1 q hsc) fun hx ↦ (h.shared.2 q (hx.resolve_right id)).1 hsc

end

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.plan_restart
