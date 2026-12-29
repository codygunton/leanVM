module

public import ProverAsm.Runtime.X64.Topology.EffectDef

/-!
# Part of `Body` (x86-64)

Declarations of `ProverAsm.Runtime.X64.Topology.Body`:
`Body`, `WrOk`, `call`, `write`, `up`, `blk_byte`, `start`, `mem_live`.
-/

namespace ProverAsm.Runtime.Topo

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime

@[expose] public section

/-- **The bytes `W` are the function's to write**: data memory at the entry, not of the runtime or of a block it
took, in no GOT slot of the runtime's. -/
def WrOk [Kraken.Labels] (σ0 : RtState) (take : List Blk) (m0 : MachineData) (W : BitVec 64 → Prop) : Prop :=
  (∀ p, W p → (m0.dmem.get? p).isSome ∧ ¬ Zone σ0 take m0 p) ∧
    ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ W (gotAddr l + BitVec.ofNat 64 i)

/-- **A state of the function's body.** -/
structure Body [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (take : List Blk) (W : BitVec 64 → Prop) (R : List Blk)
    (m0 : MachineData) (σ : RtState) (L : List Blk) (m : MachineData) : Prop where
  kept : KeptOff (Zone σ0 take m0) m0.dmem m.dmem
  at_ : RtAt rt σ m.dmem
  same : SameOutside m0.dmem m.dmem fun p ↦ Zone σ0 take m0 p ∨ W p
  own : ∀ p, σ.own p → Zone σ0 take m0 p
  live : ∃ K, σ.live.Perm (L ++ (K ++ R))
  zone : ∀ p, InBlks L p → Zone σ0 take m0 p
  hole : HoleKept m0 m
  thr : SameThreads σ0 σ
  new : ∀ b ∈ σ.live, b ∈ σ0.live ∨ ∀ p, InRange b.1 b.2 p → Zone σ0 take m0 p

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S S' j n : Nat} {σ0 σ σ' : RtState} {W G V : BitVec 64 → Prop}
  {take give tk gv L L' R : List Blk} {m0 m m' : MachineData} {a p : BitVec 64}

/-- The entry. -/
theorem Body.start (h : RtPre rt S σ0 m0) (hl : σ0.live.Perm (take ++ R)) : Body rt σ0 take W R m0 σ0 take m0 where
  kept := fun _ _ h ↦ h
  at_ := ⟨h.2.1, h.2.2.1, h.2.2.2.2.1⟩
  same := fun _ _ ↦ rfl
  own := fun _ h ↦ .inl h
  live := ⟨[], hl⟩
  zone := fun _ h ↦ .inr (.inr h)
  hole := HoleKept.refl m0
  thr := ⟨rfl, rfl⟩
  new := fun _ h ↦ .inl h

/-- What a callee may find is what the function may. -/
theorem Body.up (h : Body rt σ0 take W R m0 σ L m) (ht : ∀ p, InBlks tk p → InBlks L p) (hz : Zone σ tk m p) :
    Zone σ0 take m0 p := by
  rcases hz with h' | h' | h'
  · exact h.own p h'
  · exact (isNone_of_keptOff h.kept h').elim id fun hn ↦ .inr (.inl hn)
  · exact h.zone p (ht p h')

/-- A live block of the function. -/
theorem Body.mem_live (h : Body rt σ0 take W R m0 σ L m) {b : Blk} (hb : b ∈ L) : b ∈ σ.live :=
  let ⟨_, hK⟩ := h.live
  hK.mem_iff.mpr (List.mem_append_left _ hb)

/-- The bytes of the function's blocks are data memory, not the runtime's. -/
theorem Body.blk_byte (h : Body rt σ0 take W R m0 σ L m) (hp : InBlks L p) :
    (m.dmem.get? p).isSome ∧ ¬ σ.own p := by
  obtain ⟨b, hb, hp⟩ := hp
  obtain ⟨i, hi, rfl⟩ := inRange_off hp
  have hl := h.mem_live hb
  exact ⟨(h.at_.2.1.2.2 b hl).1 i hi, h.at_.2.1.1 b hl i hi⟩

/-- **The function's own writes.** -/
theorem Body.write (h : Body rt σ0 take W R m0 σ L m) (hW : WrOk σ0 take m0 W) (hk : Kept m.dmem m'.dmem)
    (hs : SameOutside m.dmem m'.dmem V) (hV : ∀ p, V p → W p ∨ InBlks L p) :
    Body rt σ0 take W R m0 σ L m' := by
  have hown : ∀ p, V p → (m.dmem.get? p).isSome ∧ ¬ σ.own p := fun p hp ↦ (hV p hp).elim
    (fun hw ↦ ⟨h.kept p (hW.1 p hw).2 (hW.1 p hw).1, fun ho ↦ (hW.1 p hw).2 (h.own p ho)⟩) h.blk_byte
  have hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ V (gotAddr l + BitVec.ofNat 64 i) := fun l hl i hi hv ↦
    (hV _ hv).elim (hW.2 l hl i hi) fun ⟨b, hb, hin⟩ ↦ h.at_.2.2.2.1 b (h.mem_live hb) l hl i hi hin
  exact {
    kept := fun p hz hp ↦ hk p (h.kept p hz hp)
    at_ := ⟨rt.inv_frame σ _ _ h.at_.1 fun p hp ↦ hs p fun hv ↦ (hown p hv).2 hp, LiveApart.of_kept h.at_.2.1 hk,
      GotSlots.of_sameOutside h.at_.2.2 hs hgot⟩
    same := fun p hp ↦ (hs p fun hv ↦ hp ((hV p hv).elim .inr fun hb ↦ .inl (h.zone p hb))).trans (h.same p hp)
    own := h.own
    live := h.live
    zone := h.zone
    hole := h.hole.trans (HoleKept.of_sameOutside hs fun p hp ↦ (hown p hp).1)
    thr := h.thr
    new := h.new }

/-- **A call** that takes the blocks `tk` of `L` and gives `gv`; it writes what the function may write. -/
theorem Body.call (h : Body rt σ0 take W R m0 σ L m) (e : Eff rt S' σ σ' G tk gv m m') (hL : L.Perm (tk ++ L'))
    (hG : ∀ p, G p ∨ scratch m S' p → W p ∨ InBlks L p) : Body rt σ0 take W R m0 σ' (gv ++ L') m' := by
  have ht : ∀ p, InBlks tk p → InBlks L p := fun p ⟨b, hb, hp⟩ ↦
    ⟨b, hL.mem_iff.mpr (List.mem_append_left _ hb), hp⟩
  refine ⟨fun p hz hp ↦ e.post.1.2 p (fun h' ↦ hz (h'.elim (h.own p) fun hb ↦ h.zone p (ht p hb))) (h.kept p hz hp),
    ⟨e.post.2.1, e.post.2.2.1, e.post.got⟩, fun p hp ↦ ?_,
    fun p hp ↦ h.up ht (e.own p hp), ?_, fun p ⟨b, hb, hp⟩ ↦ ?_, h.hole.trans e.hole,
    ⟨e.post.threads.1.trans h.thr.1, e.post.threads.2.trans h.thr.2⟩,
    fun b hb ↦ (e.new b hb).elim (h.new b) fun hn ↦ .inr fun p hp ↦ h.up ht (hn p hp)⟩
  · refine (e.post.2.2.2.1 p fun h' ↦ hp ?_).trans (h.same p hp)
    have hgo : G p ∨ scratch m S' p → Zone σ0 take m0 p ∨ W p := fun hg ↦
      (hG p hg).elim .inr fun hb ↦ .inl (h.zone p hb)
    rcases h' with h' | h' | (h' | h') | h'
    · exact .inl (h.own p h')
    · exact hgo (.inr h')
    · exact hgo (.inl h')
    · exact .inl (h.zone p (ht p h'))
    · exact .inl (h.up ht (.inr (.inl h')))
  · obtain ⟨K, hK⟩ := h.live
    have h1 : σ.live.Perm (tk ++ (L' ++ (K ++ R))) := by
      rw [← List.append_assoc]
      exact hK.trans (hL.append_right _)
    obtain ⟨lk, hlk⟩ := e.live _ h1
    refine ⟨lk ++ K, hlk.trans ?_⟩
    rw [List.append_assoc, List.append_assoc]
    exact (List.perm_append_comm_assoc lk L' (K ++ R)).append_left gv
  · rcases List.mem_append.mp hb with hb | hb
    · exact h.up ht (e.fresh b hb p hp)
    · exact h.zone p ⟨b, hL.mem_iff.mpr (List.mem_append_right _ hb), hp⟩

end

end

end ProverAsm.Runtime.Topo
