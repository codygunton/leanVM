module

public import ProverAsm.Commit.X64.Keep.RunBounds
import ProverAsm.Heavy

/-!
# The live blocks at the boundaries of a sink call

The sink hands out one block, the flags, and puts it in the job's heap. So at the end of a dispatch each block that no
worker has in its hands is one of the start (`Base`), or it is in the job's heap (`SinkCodeStepsOnce.known`). This is
false between `calloc` and the end of `Once::call`. There the opener knows the one other block: it is in RAX.

- `Counted`: no other block. `RunKnown`: the representation, `Counted` while no claim has the call open, and the blocks
  `H0` still in the job's heap.
- `RunCallK`: a boundary, and what its opener knows: `Counted` at boundary `3`, before `calloc`, and `Counted` but for
  the block in RAX at boundary `4`.
- `RunNew`: what a segment did to the held blocks. `RunCallK.next`: the next boundary from it.
- `RunCallK.stable`: another claim's segment. It makes no held block, because it is not the opener's.
- `RunCall.box_kept`: with the flags allocated no segment changes the two words that name the job's heap.
- `RunKnown.final`: the field `final`. The model's memory can hold any bytes in `keepArena`, off the flags.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit (HeldBlock)
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle

@[expose] public section

/-- **Each held block is in `Base` or in the job's heap.** -/
def Counted (Base : BitVec 64 × Nat → Prop) (T : Nat) (m0 : MachineData) (pin : JPins) (M : DataMem) (γ : Ghost) :
    Prop :=
  ∀ x, HeldBlock T γ x → Base x ∨ x ∈ readHeap 4 m0 pin M

/-- **What a segment from boundary `b` of claim `c` did to the held blocks.** `ax` and `ax'` are RAX before and after
it. A claim without its call open makes none. The opener makes at most one, the block in RAX after `calloc`. Its last
segment puts that block in the job's heap. -/
def RunNew (T : Nat) (m0 : MachineData) (pin : JPins) (cx : Ctx) (c : Claim) (b : Nat) (γ γ' : Ghost)
    (s : DataMem × (Claim → RLoc)) (ax ax' : BitVec 64) (M' : DataMem) : Prop :=
  (¬Opens s c → ∀ x, HeldBlock T γ' x → HeldBlock T γ x) ∧
    (Opens s c → b = 3 ∧ (∀ x, HeldBlock T γ' x → HeldBlock T γ x ∨ x = (ax', cx.G0)) ∨
      b = 4 ∧ (∀ x, HeldBlock T γ' x → HeldBlock T γ x) ∧ (ax, cx.G0) ∈ readHeap 4 m0 pin M')

theorem RunNew.same {T : Nat} {m0 : MachineData} {pin : JPins} {cx : Ctx} {c : Claim} {b : Nat} {γ : Ghost}
    {s : DataMem × (Claim → RLoc)} {ax ax' : BitVec 64} {M' : DataMem} (h : ¬Opens s c) :
    RunNew T m0 pin cx c b γ γ s ax ax' M' :=
  ⟨fun _ _ hx ↦ hx, fun ho ↦ absurd ho h⟩

section
variable [Host]

/-- **The representation, with the live blocks counted** while no claim has the call open, and `H0` in the heap. -/
def RunKnown (Base : BitVec 64 × Nat → Prop) (H0 : List (BitVec 64 × Nat)) (rt : Runtime) (cx : Ctx) (σ0 : RtState)
    (T : Nat) (sc : Scratches) (m0 : MachineData) (pin : JPins) (a : BitVec 64) (w : Nat) (M : DataMem) (γ : Ghost)
    (s : DataMem × (Claim → RLoc)) : Prop :=
  RunRep rt cx σ0 T sc 4 m0 pin a w M γ s ∧ ((∀ c, ¬Opens s c) → Counted Base T m0 pin M γ) ∧
    ∀ x ∈ H0, x ∈ readHeap 4 m0 pin M

/-- **A boundary, with the live blocks counted.** -/
def RunCallK (Base : BitVec 64 × Nat → Prop) (H0 : List (BitVec 64 × Nat)) (rt : Runtime) (Ss Sc Sx S0 : Nat)
    (σ0 : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (msg : List K) (pin : JPins) (cx : Ctx)
    (a : BitVec 64) (ka ki kk kq w : Nat) (c : Claim) (i : Nat) (m : MachineData) (b : Nat) (γ : Ghost)
    (on : Option OnceRun) (st : MachineState) (s : DataMem × (Claim → RLoc)) : Prop :=
  RunCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kk kq w c i m b γ on st s ∧
    (((∀ c', ¬Opens s c') → Counted Base T m0 pin st.data.dmem γ) ∧ ∀ x ∈ H0, x ∈ readHeap 4 m0 pin st.data.dmem) ∧
    (Opens s c → (b = 3 → Counted Base T m0 pin st.data.dmem γ) ∧
      (b = 4 → ∀ x, HeldBlock T γ x → Base x ∨ x ∈ readHeap 4 m0 pin st.data.dmem ∨ x = (reg st.data .rax, cx.G0)))

end

end

public section

section
variable [Host] {Base : BitVec 64 × Nat → Prop} {H0 : List (BitVec 64 × Nat)} {rt : Runtime} {S Ss Sc Sx S0 : Nat}
  {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {msg : List K} {m0 : MachineData} {pin : JPins}
  {cx : Ctx} {a : BitVec 64} {ka ki kk kq w : Nat} {c : Claim} {i : Nat} {m : MachineData} {b : Nat} {γ γ' : Ghost}
  {on on' : Option OnceRun} {st st' : MachineState} {s s' : DataMem × (Claim → RLoc)} {M M' : DataMem}
  {x : BitVec 64 × Nat}

/-! ## The job's heap in two memories -/

/-- While a claim has the call open the job's heap has no flags, so its blocks are in the heap of each memory. -/
theorem heap_open (hR : RunRep rt cx σ0 T sc 4 m0 pin a w M γ s) (ho : Opens s c) (hx : x ∈ readHeap 4 m0 pin M)
    (M' : DataMem) : x ∈ readHeap 4 m0 pin M' := by
  rcases List.mem_append.mp hx with hx | hx
  · rw [heap_running (hR.cold ho).1] at hx
    cases hx
  · exact List.mem_append_right _ hx

/-- **The job's heap keeps its blocks**, if the two words that name the flags stay. -/
theorem heap_kept (hR : RunRep rt cx σ0 T sc 4 m0 pin a w M γ s) (hR' : RunRep rt cx σ0 T sc 4 m0 pin a w M' γ' s')
    (hd : OnceDone (frameAt m0 1344) s.1 → OnceDone (frameAt m0 1344) s'.1)
    (hbox : OnceDone (frameAt m0 1344) s.1 → ∀ q, InRange (lockAt m0) 16 q → M'.get? q = M.get? q)
    (hx : x ∈ readHeap 4 m0 pin M) : x ∈ readHeap 4 m0 pin M' := by
  rcases List.mem_append.mp hx with hx | hx
  swap
  · exact List.mem_append_right _ hx
  refine List.mem_append_left _ ?_
  rcases hR.2 with hC | ⟨_, _, hO⟩
  swap
  · rw [heap_running hO.run] at hx
    cases hx
  obtain ⟨h0, rfl⟩ := mem_merkleHeap_iff.mp hx
  have ho : OnceDone (frameAt m0 1344) s.1 := (samePRep_once (J := readJ m0 4 pin) readJ_header hC.rep.1).mp h0
  have hw := (hR'.closed_of_once (hd ho)).2
  have hb : ∀ j < 16, M'.get? (lockAt m0 + BitVec.ofNat 64 j) = M.get? (lockAt m0 + BitVec.ofNat 64 j) := fun j hj ↦
    hbox ho _ (ProverAsm.Runtime.inRange_add hj)
  have e1 : wordOf M' (frameAt m0 1344 + BitVec.ofNat 64 mbFlagsPtr) 8 =
      wordOf M (frameAt m0 1344 + BitVec.ofNat 64 mbFlagsPtr) 8 :=
    wordOf_congr fun j hj ↦ hb j (Nat.lt_trans hj (by decide))
  have e2 : wordOf M' (frameAt m0 1344 + BitVec.ofNat 64 mbFlagsLen) 8 =
      wordOf M (frameAt m0 1344 + BitVec.ofNat 64 mbFlagsLen) 8 := wordOf_congr fun j hj ↦ by
    have h8 := hb (8 + j) (by omega)
    have ej : lockAt m0 + BitVec.ofNat 64 (8 + j) =
        frameAt m0 1344 + BitVec.ofNat 64 mbFlagsLen + BitVec.ofNat 64 j := box_len (frameAt m0 1344) j
    rwa [ej] at h8
  exact mem_merkleHeap_iff.mpr ⟨hw.2, Prod.ext (congrArg (BitVec.ofNat 64) e1.symm) e2.symm⟩

/-! ## The segments -/

/-- **With the flags allocated, a claim without its call open writes no byte of the `OnceLock`.** -/
theorem RunCall.box_wr (h : RunCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kk kq w c i m b γ on st s)
    (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 4 pin cx a) (hidle : ¬Opens s c) {q : BitVec 64}
    (hq : InRange (lockAt m0) 16 q) : ¬runWr Ss σ0 m0 msg pin cx w c i m b s q := fun hw ↦ by
  obtain ⟨σp, dp, hps⟩ := hs.pins
  have hstk : ¬scratchRet m Ss q := fun h' ↦ h.off.job q h' (lockBox_job (by decide) hq)
  rcases h with ⟨hb, h, -⟩ | ⟨k, rfl, h⟩
  · refine low_cases (P := fun b ↦ ¬runWr Ss σ0 m0 msg pin cx w c i m b s q) hstk hstk hstk ?_ ?_ hstk hb hw
    · exact fun hw ↦ hw.elim hstk fun hw ↦ hidle hw.1
    · exact fun hw ↦ hw.elim hstk fun hw ↦ hidle hw.1
  · exact laterSets_once hs.pre hs.stack hps c i σ0 (b := k + 2) (s := dropRun s) (by omega) h.call.base.2
      (callAt_rep h.call.base.1) (Nat.lt_trans hq (by decide)) (.inr hw)

/-- **With the flags allocated, a segment of a claim without its call open keeps the two words that name them.** -/
theorem RunCall.box_kept (h : RunCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kk kq w c i m b γ on st s)
    (hs : RunSite rt S Ss σ0 T pool wp cell sc msg m0 4 pin cx a) (ho : OnceDone (frameAt m0 1344) s.1)
    (hidle : ¬Opens s c) (hown : ∀ q, readJ m0 4 pin q → ¬γ.rt.own q)
    (hsame : SameOutside st.data.dmem M' fun q ↦ runWr Ss σ0 m0 msg pin cx w c i m b s q ∨ γ.rt.own q ∨
      (st.data.dmem.get? q).isNone ∨ InRange (lockWord m0) 4 q ∨
        ∃ x ∈ sinkL m0 (ctrWords m0 pin) st.data.dmem, InRange x.1 x.2 q) (q : BitVec 64)
    (hq : InRange (lockAt m0) 16 q) : M'.get? q = st.data.dmem.get? q := by
  obtain ⟨σp, dp, hps⟩ := hs.pins
  have hrep := (h.rep.closed_of_once ho).1.rep.1
  have hj : readJ m0 4 pin q := lockBox_job (by decide) hq
  refine hsame q ?_
  rintro (hw | hw | hw | hw | ⟨x, hx, hw⟩)
  · exact h.box_wr hs hidle hq hw
  · exact hown q hj hw
  · have hm := prep_mapped hs hrep hj
    rw [Option.isNone_iff_eq_none.mp hw] at hm
    cases hm
  · exact box_off_word hq hw
  · exact sinkL_not_hdr hs.pre hs.stack hps (fun _ hq ↦ ctrWords_in hq) hrep (fun _ _ ↦ rfl) hx hw
      (lockBox_hdr (n := 16) (by decide) hq)

/-- A segment keeps the flags allocated. -/
theorem runSeg_once
    (hs' : s' = runSteps (((runSegs cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0)
      (builder0 4 m0).cut (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a) (winTask cx pin w) c i).getD b []).map
        (liftStep c)) s)
    (h' : RunCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kk kq w c i m (b + 1) γ' on' st' s')
    (ho : OnceDone (frameAt m0 1344) s.1) : OnceDone (frameAt m0 1344) s'.1 := by
  by_cases h4 : 4 ≤ b
  · exact h'.done5 (by omega)
  have hc : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl
  · have e : s' = s := hs'.trans (congrArg (fun l ↦ runSteps (l.map (liftStep c)) s)
      (runSegs_zero _ _ _ _ _ _ _ _ _ c i))
    rwa [e]
  · have e : s' = s := hs'.trans (congrArg (fun l ↦ runSteps (l.map (liftStep c)) s)
      (runSegs_one _ _ _ _ _ _ _ _ _ c i))
    rwa [e]
  · have e : s' = liftStep c (RunStep.fn (frameAt m0 1344) .opens) s :=
      hs'.trans (congrArg (fun l ↦ runSteps (l.map (liftStep c)) s) (runSegs_two _ _ _ _ _ _ _ _ _ c i))
    rwa [e, opens_done ho]
  · have e : s' = s := hs'.trans (congrArg (fun l ↦ runSteps (l.map (liftStep c)) s)
      (runSegs_three _ _ _ _ _ _ _ _ _ c i))
    rwa [e]

/-- **The next boundary, with the live blocks counted.** -/
theorem RunCallK.next (hA : RunCallK Base H0 rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kk kq w c i m b γ on st s)
    (hA' : RunCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kk kq w c i m (b + 1) γ' on' st' s')
    (hN : RunNew T m0 pin cx c b γ γ' s (reg st.data .rax) (reg st'.data .rax) st'.data.dmem)
    (hoth : ∀ c', c' ≠ c → s'.2 c' = s.2 c') (h3 : b = 3 → s' = s)
    (hd : OnceDone (frameAt m0 1344) s.1 → OnceDone (frameAt m0 1344) s'.1)
    (hbox : ¬Opens s c → OnceDone (frameAt m0 1344) s.1 → ∀ q, InRange (lockAt m0) 16 q →
      st'.data.dmem.get? q = st.data.dmem.get? q) :
    RunCallK Base H0 rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kk kq w c i m (b + 1) γ' on' st' s' := by
  obtain ⟨h, ⟨hK, h0⟩, hB⟩ := hA
  have hR := h.rep
  have hR' := hA'.rep
  -- the job's heap keeps its blocks
  have hm : ∀ x ∈ readHeap 4 m0 pin st.data.dmem, x ∈ readHeap 4 m0 pin st'.data.dmem := fun x hx ↦ by
    by_cases ho : ∃ c', Opens s c'
    · obtain ⟨c', ho⟩ := ho
      exact heap_open hR ho hx _
    · exact heap_kept hR hR' hd (hbox fun h ↦ ho ⟨c, h⟩) hx
  have h0' : ∀ x ∈ H0, x ∈ readHeap 4 m0 pin st'.data.dmem := fun x hx ↦ hm x (h0 x hx)
  have all : Counted Base T m0 pin st'.data.dmem γ' →
      RunCallK Base H0 rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kk kq w c i m (b + 1) γ' on' st' s' := fun hc ↦
    ⟨hA', ⟨fun _ ↦ hc, h0'⟩, fun _ ↦ ⟨fun _ ↦ hc, fun _ x hx ↦ (hc x hx).imp_right .inl⟩⟩
  by_cases ho : Opens s c
  · rcases hN.2 ho with ⟨rfl, hx⟩ | ⟨rfl, hx, hin⟩
    · -- `calloc`
      have e := h3 rfl
      subst e
      refine ⟨hA', ⟨fun hn ↦ absurd ho (hn c), h0'⟩, fun _ ↦ ⟨fun e ↦ absurd e (by decide), fun _ x hh ↦ ?_⟩⟩
      rcases hx x hh with hh | e
      · exact ((hB ho).1 rfl x hh).imp_right fun h ↦ .inl (hm x h)
      · exact .inr (.inr e)
    · -- the publication
      refine all fun x hh ↦ ?_
      rcases (hB ho).2 rfl x (hx x hh) with h1 | h1 | h1
      · exact .inl h1
      · exact .inr (hm x h1)
      · exact .inr (by rw [h1]; exact hin)
  by_cases hn : ∀ c', ¬Opens s c'
  · exact all fun x hh ↦ (hK hn x (hN.1 ho x hh)).imp_right (hm x)
  · -- another claim has the call open
    obtain ⟨c', ho'⟩ : ∃ c', Opens s c' := Classical.byContradiction fun h ↦ hn fun c' ho' ↦ h ⟨c', ho'⟩
    have hne : c' ≠ c := fun e ↦ ho (e ▸ ho')
    have ho2 : Opens s' c' := by
      unfold Opens
      rw [hoth c' hne]
      exact ho'
    exact ⟨hA', ⟨fun hn' ↦ absurd ho2 (hn' c'), h0'⟩, fun hc ↦ absurd (hR'.one ho2 hc) hne⟩

/-- **The field `stable`**, from the boundary after the other claim's segment. -/
theorem RunCallK.stable (hA : RunCallK Base H0 rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kk kq w c i m b γ on st s)
    (hA' : RunCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kk kq w c i m b γ' on
      ⟨{ st.data with dmem := M' }, st.pc⟩ s')
    (hloc : s'.2 c = s.2 c) (hR' : RunKnown Base H0 rt cx σ0 T sc m0 pin a w M' γ' s')
    (hback : (∃ c', c' ≠ c ∧ Opens s c') ∨ ∀ x, HeldBlock T γ' x → HeldBlock T γ x) :
    RunCallK Base H0 rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kk kq w c i m b γ' on
      ⟨{ st.data with dmem := M' }, st.pc⟩ s' := by
  refine ⟨hA', hR'.2, fun ho' ↦ ?_⟩
  have ho : Opens s c := by
    unfold Opens at ho' ⊢
    rwa [hloc] at ho'
  have hR := hA.1.rep
  have hb := hback.resolve_left fun ⟨_, hne, h1⟩ ↦ hne (hR.one h1 ho)
  exact ⟨fun e x hx ↦ ((hA.2.2 ho).1 e x (hb x hx)).imp_right fun h ↦ heap_open hR ho h _,
    fun e x hx ↦ ((hA.2.2 ho).2 e x (hb x hx)).imp_right (Or.imp_left fun h ↦ heap_open hR ho h _)⟩

/-- **The field `reads`.** -/
theorem RunKnown.silent (h : RunKnown Base H0 rt cx σ0 T sc m0 pin a w M γ s) (hG : GhostOk rt T γ' M')
    (hF : ∀ x, HeldBlock T γ x → HeldBlock T γ' x) (hB : ∀ x, HeldBlock T γ' x → HeldBlock T γ x)
    (hk : ∀ q, JobByte (readJ m0 4 pin) (merkleHeap (frameAt m0 1344)) M q → M'.get? q = M.get? q) :
    RunKnown Base H0 rt cx σ0 T sc m0 pin a w M' γ' s := by
  have e : readHeap 4 m0 pin M' = readHeap 4 m0 pin M :=
    congrArg (fun l : List (BitVec 64 × Nat) ↦ l ++ (pinRegions 4 m0 pin).tail)
      (merkleHeap_hdr M M' fun q hq ↦ hk q (.inl (readJ_hdr hq)))
  refine ⟨h.1.silent hG hF hk, fun hn x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [e]
    exact h.2.1 hn x (hB x hx)
  · rw [e]
    exact h.2.2 x hx

/-- **The field `final`.** The renaming of the flags says nothing of `keepArena` off the flags' block, so the model's
memory can hold the machine's bytes there. -/
theorem RunKnown.final (h : RunKnown Base H0 rt cx σ0 T sc m0 pin a w M γ s) (hn : ∀ c, ¬Opens s c) :
    ∃ d, MerkleSame (frameAt m0 1344) (keepArena σ0 T sc 4 m0 pin) (keepFree T sc) d s.1 ∧
      ∀ q, JobByte (readJ m0 4 pin) (readHeap 4 m0 pin) M q ∨ keepArena σ0 T sc 4 m0 pin q → M.get? q = d.get? q := by
  have hC : RunClosed cx σ0 T sc 4 m0 pin a w M γ s := by
    rcases h.1.2 with hC | ⟨c, _, hO⟩
    · exact hC
    · exact absurd ((hO.one c).mpr rfl) (hn c)
  obtain ⟨d, hs, hj⟩ := readPRepAt_finalH w M (dropRun s) hC.rep
  have hin : ∀ q, keepArena σ0 T sc 4 m0 pin q → (patch d M (keepArena σ0 T sc 4 m0 pin)).get? q = M.get? q :=
    fun q hq ↦ by rw [get?_patch, ite_eq_left hq]
  have hout : ∀ q, ¬keepArena σ0 T sc 4 m0 pin q → (patch d M (keepArena σ0 T sc 4 m0 pin)).get? q = d.get? q :=
    fun q hq ↦ by rw [get?_patch, ite_eq_right hq]
  have hjob : ∀ q, JobByte (readJ m0 4 pin) (readHeap 4 m0 pin) M q →
      (patch d M (keepArena σ0 T sc 4 m0 pin)).get? q = d.get? q := fun q hq ↦ by
    by_cases ha : keepArena σ0 T sc 4 m0 pin q
    · exact (hin q ha).trans (hj q hq)
    · exact hout q ha
  have hhdr : ∀ i < mbBytes, (patch d M (keepArena σ0 T sc 4 m0 pin)).get? (frameAt m0 1344 + BitVec.ofNat 64 i) =
      d.get? (frameAt m0 1344 + BitVec.ofNat 64 i) := fun i hi ↦ hjob _ (.inl (readJ_header i hi))
  have hhM : ∀ i < mbBytes, M.get? (frameAt m0 1344 + BitVec.ofNat 64 i) =
      d.get? (frameAt m0 1344 + BitVec.ofNat 64 i) := fun i hi ↦ hj _ (.inl (readJ_header i hi))
  obtain ⟨o1, p1, l1, i1, -⟩ := hdr_words (cx := cx) (Arena := keepArena σ0 T sc 4 m0 pin) hhdr
  obtain ⟨o2, p2, l2, -, -⟩ := hdr_words (cx := cx) (Arena := keepArena σ0 T sc 4 m0 pin) hhM
  refine ⟨patch d M (keepArena σ0 T sc 4 m0 pin), ⟨fun q ha hf hp ↦ (hout q ha).trans (hs.outside q ha hf hp),
    fun i hi hp ↦ (hhdr i hi).trans (hs.header i hi hp), fun i hi ↦ ?_, fun ho i hi ↦ ?_, fun ho ↦
      i1.trans (hs.flagsIn (o1.mp ho))⟩, fun q hq ↦ ?_⟩
  · rw [hhdr (mbFlagsPtr + i) (by unfold mbFlagsPtr mbBytes; omega)]
    exact hs.ptrMapped i hi
  · rw [l1] at hi
    have hd := o1.mp ho
    rw [p1]
    refine (hjob _ (.inr ⟨_, readHeap_sub _ _ (mem_merkleHeap_iff.mpr ⟨o2.mpr hd, rfl⟩), ?_⟩)).trans (hs.flags hd i hi)
    show InRange (flagsPtr (frameAt m0 1344) M) (flagsLen (frameAt m0 1344) M)
      (flagsPtr (frameAt m0 1344) d + BitVec.ofNat 64 i)
    rw [p2, l2]
    exact ProverAsm.Runtime.inRange_add hi
  · by_cases ha : keepArena σ0 T sc 4 m0 pin q
    · exact (hin q ha).symm
    · exact (hj q (hq.resolve_right ha)).trans (hout q ha).symm

end

end

#guard_axioms heap_kept
#guard_axioms RunCall.box_kept
#guard_axioms runSeg_once
#guard_axioms RunCallK.next
#guard_axioms RunCallK.stable
#guard_axioms RunKnown.silent
#guard_axioms RunKnown.final

end ProverAsm.Commit.X64.Keep
