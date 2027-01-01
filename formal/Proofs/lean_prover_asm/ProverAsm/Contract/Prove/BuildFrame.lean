module

public import ProverAsm.Contract.Prove.Assembly
import ProverAsm.Heavy

/-!
# The enclosing frame across `layout::build`

`layout::build` (118 to 2656) dispatches and frees blocks of the caller. `FragmentFrame` speaks of the runtime, the pool
and the scratches' lines, which all change.

- `Calm`: a byte that such a stage leaves alone, but for its value: data memory that is none of the runtime's, in no
  scratch and in no freed block. `Calm.after`: what holds of it at the end.
- `frame_dispatch`: the frame at the end, with no other region.
- `frame_with`: the frame with regions, from what each of their bytes is off.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Ood (shared_back pool_back)
open ProverAsm.Commit.X64.Ood.Entry (Safe shared_safe scratch_safe)

@[expose] public section

section
variable [Kraken.Labels] {rt rt₀ : Runtime} {S T : Nat} {σ σ' : RtState} {pool wp cell : BitVec 64} {sc : Scratches}
  {freed rs ro : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {m m' : MachineData} {q : BitVec 64}

/-- A byte that a stage which dispatches and frees the blocks `freed` keeps as data memory of its owner. -/
def Calm (σ : RtState) (m : MachineData) (T : Nat) (sc : Scratches) (freed : List (BitVec 64 × Nat))
    (q : BitVec 64) : Prop :=
  Safe σ m q ∧ ¬ InRegions (sc.regions T) q ∧ ¬ InRegions freed q

omit [Kraken.Labels] in
/-- A calm byte is none that the runtime may hand out in the stage. -/
theorem Calm.not_rt (h : Calm σ m T sc freed q) : ¬ (RtMem σ T sc.lines m.dmem q ∨ InRegions freed q) := by
  rintro ((hx | hx | ⟨i, hi, hx⟩) | hx)
  · exact h.1.2 hx
  · exact ProverAsm.Runtime.not_none_of_some h.1.1 hx
  · exact h.2.1 ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, hx⟩
  · exact h.2.2 hx

/-- **A calm byte at the stage's end**: still data memory and none of the runtime's, in no scratch, and each live block
that has it was live. -/
theorem Calm.after (h : Calm σ m T sc freed q) (hD : DispatchRt rt σ σ' pool wp cell T sc freed lines' m m')
    (hk : KeptOff (fun p ↦ RtMem σ T sc.lines m.dmem p ∨ InRegions freed p) m.dmem m'.dmem)
        : Safe σ' m' q ∧ ¬ InRegions ({ sc with lines := lines' }.regions T) q ∧
      ∀ b ∈ σ'.live, InRange b.1 b.2 q → b ∈ σ.live := by
  refine ⟨⟨hk q h.not_rt h.1.1, fun ho ↦ ?_⟩, fun ⟨r, hr, hx⟩ ↦ ?_, fun b hb hx ↦ ?_⟩
  · rcases hD.2.2.2.2.2.2.1 q ho with hx | hx | ⟨b, hb, hx⟩
    · exact h.1.2 hx
    · exact h.not_rt (.inl (.inr (.inl hx)))
    · rcases List.mem_append.mp hb with hb | hb
      · exact h.2.2 ⟨b, hb, hx⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
        exact h.not_rt (.inl (.inr (.inr ⟨i, List.mem_range.mp hi, hx⟩)))
  · obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact h.2.1 ⟨_, List.mem_flatMap.mpr ⟨i, hi, List.mem_cons_self⟩, hx⟩
    · obtain rfl := List.mem_singleton.mp hr
      exact h.not_rt (hD.2.2.2.2.1 i (List.mem_range.mp hi) q hx)
  · by_contra hn
    exact h.not_rt (hD.2.2.2.2.2.1 b hb hn q hx)

/-- **The enclosing frame after a stage that dispatches** and frees `freed`, blocks that were live, off the stack and
among the frame's regions. `hix`: the regions `ro` that the threads also read are none of them. `hro`: what the
    pool's threads only read is as it was. -/
theorem frame_dispatch (hF : FragmentFrame σ pool wp cell T sc S 2888 rs m ro)
    (hix : ∀ r ∈ ro, r ∉ freed ∧ r ≠ (Fragment.fragBase m, 2888 + 8)) (hRt : RtPre rt₀ S σ m) (hS : 8 ≤ S)
    (hP : PoolReady σ T pool wp cell sc m.dmem) (hD : DispatchRt rt σ σ' pool wp cell T sc freed lines' m m')
    (hk : KeptOff (fun p ↦ RtMem σ T sc.lines m.dmem p ∨ InRegions freed p) m.dmem m'.dmem)
        (hr : rspOf m' = rspOf m) (hlive : ∀ b ∈ freed, b ∈ σ.live)
    (hrs : ∀ b ∈ freed, b ∈ rs) (hst : ∀ q, InRegions freed q → ¬ scratchRet m S q)
    (hro : ∀ q, ThreadRo q → m'.dmem.get? q = m.dmem.get? q) :
    FragmentFrame σ' pool wp cell T { sc with lines := lines' } S 2888 [] m' [] := by
  have hla := hRt.2.2.1
  have hsh := hF.sharedApart
  have hfb : Fragment.fragBase m' = Fragment.fragBase m := by
    show rspOf m' - BitVec.ofNat 64 8 = rspOf m - BitVec.ofNat 64 8
    rw [hr]
  have hsr : ∀ q, scratchRet m' S q → scratchRet m S q := fun q hq ↦ by
    unfold scratchRet at hq ⊢
    rwa [hr] at hq
  have hfoff : ∀ q, Fragment.InFrag m 2888 q → ¬ InRegions freed q := fun q hq ⟨b, hb, hx⟩ ↦
    Fragment.not_apart (hla.2.2 b (hlive b hb)).2.1 hF.noWrap hx hq (hF.stackOffLive b (hlive b hb))
  have hfr : ∀ q, Fragment.InFrag m 2888 q → Calm σ m T sc freed q := fun q hq ↦
    ⟨⟨hF.isSome hRt.1 hS hq, (hF.byte hq).1⟩, (hF.byte hq).2, hfoff q hq⟩
  have hrsf : ∀ {q}, InRegions freed q → InRegions ((Fragment.fragBase m, 2888 + 8) :: rs) q := fun ⟨b, hb, hx⟩ ↦
    ⟨b, List.mem_cons_of_mem _ (hrs b hb), hx⟩
  have hshC : ∀ q, DispatchReads pool wp T cell m.dmem q ∨ WorkerMem σ wp T sc.tbs m.dmem q →
      Calm σ m T sc freed q := fun q hq ↦ by
    obtain ⟨-, -, -, h3⟩ := hsh.2.2.2.1 q hq
    refine ⟨(shared_safe hP hF hq).1, fun ⟨r, hr, hx⟩ ↦ h3 ⟨r, List.mem_append_left _ hr, hx⟩, fun hx ↦ ?_⟩
    obtain ⟨r, hr, hx⟩ := hrsf hx
    exact h3 ⟨r, List.mem_append_right _ hr, hx⟩
  have hthC : 2 ≤ T → ∀ q, ThreadRo q → Calm σ m T sc freed q := fun hT q hq ↦ by
    obtain ⟨-, h1, -, h2, h3⟩ := hsh.2.2.2.2.1 hT q hq
    refine ⟨⟨(hsh.2.2.2.2.2 hT).1 q (.inr hq), h1⟩, h2, fun hx ↦ ?_⟩
    obtain ⟨b, hb, hx⟩ := hx
    exact (hix b (h3 b (List.mem_cons_of_mem _ (hrs b hb)) hx)).1 hb
  refine ⟨by rw [hr]; exact hF.1, by rw [hr]; exact hF.2.1, fun i hi ↦ ?_, fun i hi ↦ ?_, ?_, ?_, fun q hq ↦ ?_, ?_⟩
  · rw [hr]
    exact ((hfr _ (hF.inFrag_slot (o := 0) (n := 2888) (Nat.le_refl _) (by
      rw [show ProverAsm.Statement.Commit.off (rspOf m) 0 = rspOf m from BitVec.add_zero _]
      exact ProverAsm.Runtime.inRange_add hi))).after hD hk).1.1
  · show ¬ σ'.own (Fragment.fragBase m' + _) ∧ ¬ InRegions _ (Fragment.fragBase m' + _)
    rw [hfb]
    have := (hfr _ (ProverAsm.Runtime.inRange_add hi)).after hD hk
    exact ⟨this.1.2, this.2.1⟩
  · refine ⟨fun q hp hx ↦ ?_, hsh.2.1, hsh.2.2.1, fun q hq ↦ ?_, fun hT q hq ↦ ?_, fun hT ↦ ?_⟩
    · rcases pool_back hD (.inl hp) with hp | ⟨hT, hl⟩
      · exact hsh.1 q hp hx
      · obtain ⟨-, -, h1, h2⟩ := hP.2.2.1 hT q hl
        rcases hx with hx | hx | hx | hx
        · exact h1 (.inl hx)
        · exact h1 (.inr (.inl hx))
        · exact h1 (.inr (.inr hx))
        · exact h2 hx
    · have hq0 := shared_back hD hq
      obtain ⟨h1, -, h2, h3⟩ := hsh.2.2.2.1 q hq0
      have hA := (hshC q hq0).after hD hk
      refine ⟨fun hx ↦ h1 (hsr q hx), hA.1.2, h2, fun ⟨r, hr, hx⟩ ↦ ?_⟩
      rcases List.mem_append.mp hr with hr | hr
      · exact hA.2.1 ⟨r, hr, hx⟩
      · obtain rfl := List.mem_singleton.mp hr
        refine h3 ⟨_, List.mem_append_right _ List.mem_cons_self, ?_⟩
        rw [← hfb]
        exact hx
    · obtain ⟨h1, -, h2, -, h4⟩ := hsh.2.2.2.2.1 hT q hq
      have hA := (hthC hT q hq).after hD hk
      refine ⟨fun hx ↦ h1 (hsr q hx), hA.1.2, h2, hA.2.1, fun r hr hx ↦ ?_⟩
      obtain rfl := List.mem_singleton.mp hr
      refine absurd rfl (hix _ (h4 (Fragment.fragBase m, 2888 + 8) List.mem_cons_self ?_)).2
      rw [← hfb]
      exact hx
    · have hs : StartReady σ T sc.tbs m'.dmem := hsh.2.2.2.2.2.of_agree
        (fun hT q hq h ↦ hk q (hshC q (.inr (.inr ⟨hT, hq⟩))).not_rt h) fun _ q hq ↦ hro q hq
      have hs' : StartReady σ' T sc.tbs m'.dmem := by
        unfold StartReady StartApart StartMem at hs ⊢
        rwa [hD.2.2.2.2.2.2.2.2]
      exact hs' hT
  · show GotApart (Fragment.fragBase m') (2888 + 8)
    rw [hfb]
    exact hF.gotApart
  · have hq := hsr q hq
    have hC : Calm σ m T sc freed q := ⟨⟨by
      obtain ⟨i, hi, rfl⟩ := range_offset hq
      exact hRt.1.2.2 i hi, hRt.2.2.2.1 q hq⟩, hF.stackScratch hq, fun hx ↦ hst q hx hq⟩
    exact (hC.after hD hk).2.1
  · show StackOffLive σ' (Fragment.fragBase m') (2888 + 8)
    rw [hfb]
    exact hF.stackOffLive_dispatch hRt.1 hS hD hfoff

/-- **The frame with the regions `rs`**, none of whose bytes a dispatch or the pool's threads use. What the threads only
read may be in a region of `ro`. -/
theorem frame_with (hF : FragmentFrame σ pool wp cell T sc S 2888 [] m [])
    (h1 : ∀ q, DispatchReads pool wp T cell m.dmem q ∨ WorkerMem σ wp T sc.tbs m.dmem q → ¬ InRegions rs q)
    (h2 : 2 ≤ T → ∀ q, ThreadRo q → ∀ r ∈ rs, InRange r.1 r.2 q → r ∈ ro) :
    FragmentFrame σ pool wp cell T sc S 2888 rs m ro := by
  obtain ⟨a1, a2, a3, a4, ⟨b1, b2, b3, b4, b5, b6⟩, a6, a7, a8⟩ := hF
  refine ⟨a1, a2, a3, a4, ⟨b1, b2, b3, fun q hq ↦ ?_, fun hT q hq ↦ ?_, b6⟩, a6, a7, a8⟩
  · obtain ⟨c1, c2, c3, c4⟩ := b4 q hq
    refine ⟨c1, c2, c3, fun ⟨r, hr, hx⟩ ↦ ?_⟩
    rcases List.mem_append.mp hr with hr | hr
    · exact c4 ⟨r, List.mem_append_left _ hr, hx⟩
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact c4 ⟨_, List.mem_append_right _ List.mem_cons_self, hx⟩
      · exact h1 q hq ⟨r, hr, hx⟩
  · obtain ⟨c1, c2, c3, c4, c5⟩ := b5 hT q hq
    refine ⟨c1, c2, c3, c4, fun r hr hx ↦ ?_⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact absurd (c5 _ List.mem_cons_self hx) List.not_mem_nil
    · exact h2 hT q hq r hr hx

end

end

#guard_axioms Calm.after
#guard_axioms frame_dispatch
#guard_axioms frame_with

end ProverAsm.Contract.Prove.EntryImage
