module

public import ProverAsm.Witness.X64.FromCommitted.Tail.Facts
public import ProverAsm.Witness.X64.BlockLanes.StepsFree
public import ProverAsm.Witness.X64.FromCommitted.Tail.Walks

/-!
# `from_committed` after the tasks: its calls

What the facts at the cuts survive: a leaf's writes (`Ok.leaf`), and the calls of `malloc` (`Ok.mallocEff`) and
`free` (`Ok.freeEff`), each with the callee's effect as `At2.call` asks for it. `PadDone` is the padding's
extent, its `320000` words those of the model's `block_lanes_into` on no inputs.
-/

namespace ProverAsm.Witness.X64.FromCommitted.Tail

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Witness.X64.BlockLanes.Into (tabs tls0 noCell)
open ProverAsm.Witness.X64.Tramp (eq_add_of_inRange own_or_unm)
open ProverAsm.Witness.X64.Tramp.Run (inRange_add)

@[expose] public section

/-- Word `i` of the padding's extent. -/
def padWord (depth i : Nat) : UInt64 :=
  (ProverAsm.Model.KeccakGkr.Witness.blockLanesInto depth #[] (some ⟨0, 12800⟩) ⟨fun _ ↦ 0, fun _ ↦ 0⟩).ext i

/-- **The padding's extent at `b`.** -/
def PadDone (depth : Nat) (b : BitVec 64) (d : DataMem) : Prop :=
  ∀ i < 320000, WordAt d (b + BitVec.ofNat 64 (8 * i)) 8 (padWord depth i).toNat

/-- The padding's extent survives a write off it. -/
theorem PadDone.keep {depth : Nat} {b : BitVec 64} {d d' : DataMem} (h : PadDone depth b d)
    {W : BitVec 64 → Prop} (hs : SameOutside d d' W) (hW : ∀ p, InRange b 2560000 p → ¬ W p) :
    PadDone depth b d' := fun i hi ↦
  (h i hi).of_sameOutside hs fun j hj _ ↦ hW _ (by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact Tramp.Run.inRange_add (by omega))

/-- No heap part. -/
abbrev Hn : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ ↦ False

/-- What a call into the runtime at `σ`, given `G`, may write. -/
abbrev Rc (x : Ctx) (σ : RtState) (G : BitVec 64 → Prop) (d : MachineData) (a : BitVec 64) : Prop :=
  σ.own a ∨ scratch d x.S' a ∨ G a ∨ (d.dmem.get? a).isNone

section
variable [Host] {k : Nat} {x : Ctx} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st st1 st2 : MachineState} {S : SState}

/-- The cuts' regions, without the `Vec`'s buffer or with it. -/
abbrev RsOk (c : Cut2) : Prop := c.rs = rs ∨ c.rs = rs ++ [(36, 40)]

omit [Host] in
theorem rs_ne : rs ≠ rs ++ [(36, 40)] := by decide

/-- **A leaf's writes** are clean, or in the `Vec`'s buffer. -/
theorem Ok.leaf (hx : Ok x) (hA : At2 k x.m0 224 x.Out Hn A P g st (rtRel x.own)) (hrs : RsOk A) (hB : BaseG x g)
    (hm : Match (A.envAt k g st.data) S st1.data) {lim : List (Nat × Nat × Nat)}
    (hl : ∀ q ∈ lim, q ∈ [(0, 0, 224), (1, 0, 88), (2, 0, 1), (5, 0, 40)]) (hw : writesWithin S lim = true) :
    SameOutside st.data.dmem st1.data.dmem
      (fun a ↦ Clean x a ∨ (A.rs = rs ++ [(36, 40)] ∧ InRange (g 36) 40 a)) :=
  NativeRustcX64.SameOutside.mono (hm.sameOutside_within hA.wf hw) fun _ h ↦ hx.limClean (hx.limCases hrs hB hl h)

/-- A leaf's writes from a cut without the `Vec`'s buffer. -/
theorem Ok.leaf5 (hx : Ok x) (hA : At2 k x.m0 224 x.Out Hn A P g st (rtRel x.own)) (hrs : A.rs = rs) (hB : BaseG x g)
    (hm : Match (A.envAt k g st.data) S st1.data) {lim : List (Nat × Nat × Nat)}
    (hl : ∀ q ∈ lim, q ∈ [(0, 0, 224), (1, 0, 88), (2, 0, 1), (5, 0, 40)]) (hw : writesWithin S lim = true) :
    SameOutside st.data.dmem st1.data.dmem (Clean x) :=
  (hx.leaf hA (.inl hrs) hB hm hl hw).mono fun _ h ↦ h.elim id fun h ↦ absurd (hrs.symm.trans h.1) rs_ne

/-- The runtime survives clean writes. -/
theorem RtNow.leaf {bs : List (BitVec 64 × Nat)} {d d' : DataMem} (h : RtNow x bs d) (hk : Kept d d')
    (hs : SameOutside d d' (Clean x)) : RtNow x bs d' := Tramp.RtNow.frame h hk hs fun _ hp ↦ hp.offRt

/-- A block of the function survives clean writes. -/
theorem PadDone.leaf {bs : List (BitVec 64 × Nat)} {depth : Nat} {b : BitVec 64} {d d' : DataMem}
    (h : PadDone depth b d) (hrt : RtNow x bs d) (hb : (b, 2560000) ∈ bs) (hs : SameOutside d d' (Clean x)) :
    PadDone depth b d' :=
  h.keep hs fun _ hp hc ↦ hc.notNew ((hrt.block hb hp).imp_left .inl)

/-- The entry's data memory, but the runtime's, is kept while the slots' `Vec` is live. -/
theorem Ok.keptOwn (hx : Ok x) {bs : List (BitVec 64 × Nat)} {d : DataMem} (h : KeptOff x.own x.m0.dmem d)
    (hrt : RtNow x bs d) : KeptOff x.σ0.own x.m0.dmem d := fun p hp hs ↦ by
  by_cases hsv : InRange x.sv (16 * x.written) p
  · obtain ⟨σ, hrtσ, -, hl, -⟩ := hrt
    rcases Nat.eq_zero_or_pos x.written with h0 | h0
    · rw [h0] at hsv; exact absurd hsv (Nat.not_lt_zero _)
    · have hm : (x.sv, 16 * x.written) ∈ σ.live := by rw [hl]; exact List.mem_append_right _ (hx.svLive h0)
      obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hsv
      exact (hrtσ.2.1.2.2 _ hm).1 j hj
  · exact h p (fun h ↦ h.elim hp hsv) hs

/-- RSP at a call: the frame's region. -/
theorem rsp_call (hrs : RsOk A) (hB : BaseG x g) (hm : Match (A.envAt k g st.data) S st1.data)
    (hr : S.reg .rsp = some (.ptr 0 0)) : rspOf st1.data = x.fr := by
  rw [show rspOf st1.data = _ from hm.regs .rsp _ hr]
  show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  show (((A.regions g)[0]?).map (·.1)).getD 0 = _
  rw [Cut.regions_get]
  rcases hrs with h | h <;> rw [h] <;> exact hB.1.1

/-- **A leaf at a failed allocation** reaches the stop entry. -/
theorem stop_leaf (hA : At2 k x.m0 224 x.Out Hn A P g st (rtRel x.own)) (hrs : A.rs = rs)
    (hm : Match (A.envAt k g st.data) S st1.data) (hr : S.reg .rsp = some (.ptr 0 8)) {d : Nat}
    (hs : ∀ {st : MachineState}, st.pc = Host.addrOf (k + d) → 8 ≤ (rspOf st.data).toNat →
      Mapped st.data.dmem (rspOf st.data - 8#64) 8 → Eventually (step1 Host.exe) AtStop st)
    (hpc : st1.pc = Host.addrOf (k + d)) : Eventually (step1 Host.exe) AtStop st1 :=
  hA.stop_leaf (b := g 17) (n := 232) (by
    show (A.regions g)[0]? = _
    rw [Cut.regions_get, hrs]; rfl) (by decide) hm hr (fun _ ↦ hs) hpc

/-- **A call's caller side**: the regions are data memory, apart from what the runtime at `σ` owns and from the
callee's stack. -/
theorem Ok.callRegions (hx : Ok x) (hA : At2 k x.m0 224 x.Out Hn A P g st (rtRel x.own)) (hrs : A.rs = rs)
    (hB : BaseG x g) (hm : Match (A.envAt k g st.data) S st1.data) (hr : rspOf st1.data = x.fr) {σ : RtState}
    (hown : ∀ p, σ.own p → x.σ0.own p ∨ Unm x.m0 p) {r : Nat} {b : BitVec 64} {n : Nat}
    (hb : (A.envAt k g st.data).regions[r]? = some (b, n)) {i : Nat} (hi : i < n) :
    (st1.data.dmem.get? (b + BitVec.ofNat 64 i)).isSome ∧
      ¬ (σ.own (b + BitVec.ofNat 64 i) ∨ scratch st1.data x.S' (b + BitVec.ofNat 64 i)) ∧
      ¬ (x.σ0.own (b + BitVec.ofNat 64 i) ∨ Unm x.m0 (b + BitVec.ofNat 64 i)) := by
  have hb' : (A.regions g)[r]? = some (b, n) := hb
  have hr5 : r < 5 := by
    rw [Cut.regions_get, hrs] at hb'
    refine Classical.byContradiction fun h ↦ ?_
    rw [List.getElem?_eq_none (show rs.length ≤ r from Nat.le_of_not_lt h)] at hb'
    cases hb'
  obtain ⟨h1, h2, h3⟩ := hx.regionClean (.inl hrs) hB hr5 hb' hi
  have hn : ¬ (x.σ0.own (b + BitVec.ofNat 64 i) ∨ Unm x.m0 (b + BitVec.ofNat 64 i)) :=
    fun h ↦ h.elim (fun h ↦ h1 (.inl h)) (not_unm h2)
  exact ⟨hm.kept_ro hA.wf _ (hA.wf.mapped r b n hb i hi),
    fun h ↦ h.elim (fun h ↦ hn (hown _ h)) fun h ↦ h3 (hx.calleeStack hr h), hn⟩

/-- A byte of one of the function's blocks is none of what a call writes, but for its gift. -/
theorem Ok.blockNotRc (hx : Ok x) {bs : List (BitVec 64 × Nat)} {σ : RtState} {d : MachineData}
    (hrt : RtAt x.rt σ d.dmem) (hlive : σ.live = bs ++ x.σ0.live) (hrt' : RtNow x bs d.dmem) (hr : rspOf d = x.fr)
    {G : BitVec 64 → Prop} {b : BitVec 64 × Nat} (hb : b ∈ bs) {p : BitVec 64} (hp : InRange b.1 b.2 p)
    (hG : ¬ G p) : ¬ Rc x σ G d p := by
  have hbl : b ∈ σ.live := by rw [hlive]; exact List.mem_append_left _ hb
  have hn := hrt'.block hb hp
  obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hp
  rintro (h | h | h | h)
  · exact hrt.2.1.1 b hbl j hj h
  · exact (hx.stackClean (outLow (hx.calleeStack hr h)).2).notNew (hn.imp_left .inl)
  · exact hG h
  · have := (hrt.2.1.2.2 b hbl).1 j hj
    rw [Option.isNone_iff_eq_none.mp h] at this; cases this

omit [Host] in
theorem out_of_own {σ : RtState} (hown : ∀ p, σ.own p → x.σ0.own p ∨ Unm x.m0 p) :
    (∀ a, σ.own a → x.own a ∨ Unm x.m0 a) ∧ ∀ a, x.own a → x.Out a ∨ Unm x.m0 a :=
  ⟨fun a h ↦ (hown a h).imp_left .inl, fun _ h ↦ .inl (.inr h)⟩

/-- **`malloc`** at a call from the frame. -/
theorem Ok.mallocEff (hx : Ok x) (hA : At2 k x.m0 224 x.Out Hn A P g st (rtRel x.own)) (hrs : A.rs = rs)
    (hB : BaseG x g) (hm : Match (A.envAt k g st.data) S st1.data) (hr : rspOf st1.data = x.fr)
    {bs : List (BitVec 64 × Nat)} (hrt : RtNow x bs st1.data.dmem) :
    ∃ σ, RtPre x.rt x.S' σ st1.data ∧ (∀ {b : BitVec 64 × Nat}, b ∈ bs → ∀ p, InRange b.1 b.2 p →
        ¬ Rc x σ (fun _ ↦ False) st1.data p) ∧
      ∀ st2 : MachineState, (∃ σ', Allocated x.rt x.S' σ σ' st1.data st2.data (reg st2.data .rax)
          (reg st1.data .rdi).toNat (MallocAligned (reg st1.data .rdi).toNat) Host.refuses) →
        (∀ {B : Cut2} {g' : Nat → BitVec 64} {p : Nat}, CallEff (A.envAt k g st.data) x.Out x.m0 B g' p []
          (Rc x σ (fun _ ↦ False) st1.data) st1.data st2.data (rtRel x.own)) ∧
        SameOutside st1.data.dmem st2.data.dmem (Rc x σ (fun _ ↦ False) st1.data) ∧
        ((reg st2.data .rax = 0 ∧ RtNow x bs st2.data.dmem ∧ Host.refuses) ∨
          (reg st2.data .rax ≠ 0 ∧ MallocAligned (reg st1.data .rdi).toNat (reg st2.data .rax) ∧
            RtNow x ((reg st2.data .rax, (reg st1.data .rdi).toNat) :: bs) st2.data.dmem)) := by
  have hk0 := hA.kept.trans (hm.kept_ro hA.wf)
  have hk1 := hx.keptOwn hk0.off hrt
  obtain ⟨σ, hrtσ, -, hlive, hown, hborn, hh, hthr⟩ := id hrt
  refine ⟨σ, hx.rtPre hr hk0.off hrtσ hown, fun hb p hp ↦ hx.blockNotRc hrtσ hlive hrt hr hb hp id,
    fun st2 hal ↦ ?_⟩
  obtain ⟨σ', hrp, hres⟩ := BlockLanes.Into.RtNow.malloc
    (x := ⟨x.m0, x.rt, x.S, x.S', x.σ0, x.depth, none⟩) hlive hown hborn hthr hk1 hh hal
  have ho := out_of_own hown
  refine ⟨CallEff.of_rt hrp hk0 ho.1 ho.2 (fun a h ↦ .inl (.inl (hx.calleeStack hr h))) (fun _ h ↦ h.elim)
    (fun r b n hb i hi ↦ (hx.callRegions hA hrs hB hm hr hown hb hi).1)
    (fun r b n hb i hi h ↦ (hx.callRegions hA hrs hB hm hr hown hb hi).2.1
      (h.imp_right fun h ↦ h.elim id False.elim)), hrp.frame, ?_⟩
  exact hres.imp_right fun ⟨h0, _, hal, h⟩ ↦ ⟨h0, hal, h⟩

/-- **`free`** of the function's newest block at a call from the frame. -/
theorem Ok.freeEff (hx : Ok x) (hA : At2 k x.m0 224 x.Out Hn A P g st (rtRel x.own)) (hrs : A.rs = rs)
    (hB : BaseG x g) (hm : Match (A.envAt k g st.data) S st1.data) (hr : rspOf st1.data = x.fr) {b : BitVec 64}
    {n : Nat} {bs : List (BitVec 64 × Nat)} (hrt : RtNow x ((b, n) :: bs) st1.data.dmem)
    (hrdi : reg st1.data .rdi = b) (hb0 : b ≠ 0) :
    ∃ σ, FreePre x.rt x.S' σ n st1.data ∧ (∀ {c : BitVec 64 × Nat}, c ∈ bs → ∀ p, InRange c.1 c.2 p →
        ¬ Rc x σ (InRange b n) st1.data p) ∧
      ∀ st2 : MachineState, FreePost x.rt x.S' σ n st1.data st2.data →
        (∀ {B : Cut2} {g' : Nat → BitVec 64} {p : Nat}, CallEff (A.envAt k g st.data) x.Out x.m0 B g' p []
          (Rc x σ (InRange b n) st1.data) st1.data st2.data (rtRel x.own)) ∧
        SameOutside st1.data.dmem st2.data.dmem (Rc x σ (InRange b n) st1.data) ∧ RtNow x bs st2.data.dmem := by
  have hk0 := hA.kept.trans (hm.kept_ro hA.wf)
  have hk1 := hx.keptOwn hk0.off hrt
  have hap := fun c (hc : c ∈ bs) ↦ RtNow.apart2 hrt hc
  have hat := RtNow.blockAt hrt List.mem_cons_self
  have hats := fun c (hc : c ∈ bs) ↦ RtNow.blockAt hrt (List.mem_cons_of_mem _ hc)
  obtain ⟨σ, hrtσ, -, hlive, hown, hborn, hh, hthr⟩ := id hrt
  have hmem : (b, n) ∈ σ.live := by rw [hlive]; simp
  have hG : ∀ a, InRange b n a → x.σ0.own a ∨ Unm x.m0 a := fun a h ↦ hrt.block List.mem_cons_self h
  refine ⟨σ, freePre_live (hx.rtPre hr hk0.off hrtσ hown)
    (by rw [show st1.data.regs.get64 .rdi = _ from hrdi]; exact hmem) (fun i hi h ↦ ?_),
    fun {c} hc p hp ↦ hx.blockNotRc hrtσ hlive hrt hr (List.mem_cons_of_mem _ hc) hp fun h ↦ ?_, fun st2 hpost ↦ ?_⟩
  · rw [show st1.data.regs.get64 .rdi = _ from hrdi] at h
    exact (hx.stackClean (hx.calleeRet hr h)).notNew ((hG _ (Tramp.Run.inRange_add hi)).imp_left .inl)
  · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hp
    exact Tramp.Round.not_inRange_apart (hap c hc) hat.2.1 (hats c hc).2.1 hj h
  · obtain ⟨σ', hrp, hrt2⟩ := Tramp.RtNow.free (tls0 _ _) (tls0 _ _) hlive hown hthr hborn hk1 hh noCell
      hrdi hb0 hpost
    have ho := out_of_own hown
    exact ⟨CallEff.of_rt_free hrp hk0 ho.1 ho.2 (fun a h ↦ .inl (.inl (hx.calleeStack hr h)))
      (fun a h ↦ (hG a h).imp_left .inl)
      (fun r b n hb i hi ↦ (hx.callRegions hA hrs hB hm hr hown hb hi).1)
      (fun r b n hb i hi h ↦ by
        have hc := hx.callRegions hA hrs hB hm hr hown hb hi
        rcases h with h | h | h
        · exact hc.2.1 (.inl h)
        · exact hc.2.1 (.inr h)
        · exact hc.2.2 (hG _ h)), hrp.frame, hrt2⟩

end

end

end ProverAsm.Witness.X64.FromCommitted.Tail
