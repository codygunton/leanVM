module

public import ProverAsm.Contract.Prove.HistShared
import ProverAsm.Heavy

/-!
# The history at a function's entry and at its return

- `ExecuteOncePre.hist`: `execute_once`'s precondition for `V` is one for `histVocab`, with the held blocks' bytes as the shared memory;
- **`hist_end`**: what the walk knows at the return, at the runtime that owns the shared memory with its history (`Sh`, which may say more), is a `SharedStep` for `V` from the entry.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End ProverAsm.Statement
open ProverX64V3Clmul.Shim

public section

section
variable [Kraken.Labels] {V : ExecVocab} {σ0 σ' : RtState} {H0 W : BitVec 64 → Prop} {m0 m d : MachineData}
  {F0 : HeapBlock → Prop} {rt : Runtime} {S : Nat}

omit [Kraken.Labels] in
/-- The held memory of the held memory is the held memory. -/
theorem heldMem_held {σ : RtState} {H : BitVec 64 → Prop} {d : DataMem} (hla : LiveApart σ d) {b : HeapBlock} (hb : b ∈ σ.live) :
    Meets (HeldMem σ H) b ↔ Meets H b := by
  refine ⟨fun ⟨q, hq, hin⟩ ↦ hq.elim (fun hq ↦ ⟨q, hq, hin⟩) fun ⟨b', hb', hm, hin'⟩ ↦ liveApart_eq hla hb hb' hin hin' ▸ hm,
    fun ⟨q, hq, hin⟩ ↦ ⟨q, .inl hq, hin⟩⟩

omit [Kraken.Labels] in
theorem heldMem_idem {σ : RtState} {H : BitVec 64 → Prop} {d : DataMem} (hla : LiveApart σ d) (p : BitVec 64) :
    HeldMem σ (HeldMem σ H) p ↔ HeldMem σ H p :=
  ⟨fun h ↦ h.elim id fun ⟨b, hb, hm, hin⟩ ↦ .inr ⟨b, hb, (heldMem_held hla hb).mp hm, hin⟩, .inl⟩

/-- **The return.** `hpost`: the runtime's side at the walk's runtime; `hown`, `hlive`, `hkeeps`: the runtime's
memory and the live blocks as the walk sees them; `hG`, `hRel`: the walk writes `W` and
blocks of `F0`, and releases blocks of `F0`. -/
theorem hist_end (h0 : HistPre V σ0 H0 m0 F0) {G Rel : BitVec 64 → Prop} {Sh : Shared} (hSh : ∀ {r d H}, Sh.At r d H → HistAt V σ0 H0 m0 F0 r d H)
    (hpost : RtPostRel (sharedRt rt Sh (fun _ ↦ False) fun _ ↦ True) S
      (view σ0 (HeldMem σ0 H0) fun _ ↦ False) σ' G Rel m0 d)
    (hG : ∀ p, G p → W p ∨ ∃ b, F0 b ∧ InRange b.1 b.2 p) (hRel : ∀ p, Rel p → ∃ b, F0 b ∧ InRange b.1 b.2 p)
    (hown : ∀ p, σ'.own p → Source (view σ0 (HeldMem σ0 H0) fun _ ↦ False) m0 F0 p)
    (hlive : ∀ b ∈ σ'.live, b ∈ (view σ0 (HeldMem σ0 H0) fun _ ↦ False).live ∨
      ∀ i < b.2, Source (view σ0 (HeldMem σ0 H0) fun _ ↦ False) m0 F0 (b.1 + BitVec.ofNat 64 i))
    (hkeeps : ∀ b ∈ (view σ0 (HeldMem σ0 H0) fun _ ↦ False).live, ¬ F0 b → b ∈ σ'.live) (hdf : d.df = false) (hhole : HoleKept m0 d) :
    ∃ r H, SharedStep V rt S σ0 r H0 H W (fun b ↦ F0 b ∨ V.frees σ0 m0.dmem H0 b) m0 d ∧
      (∀ b ∈ σ'.live, b ∈ r.live ∧ ¬ Meets H b ∧ ∀ i < b.2, Source (view σ0 (HeldMem σ0 H0) fun _ ↦ False) m0 F0 (b.1 + BitVec.ofNat 64 i) →
        Source σ0 m0 (fun b ↦ F0 b ∨ V.frees σ0 m0.dmem H0 b) (b.1 + BitVec.ofNat 64 i)) ∧ ∃ Hq, Sh.At r d.dmem Hq := by
  obtain ⟨r, Hq, rfl, hc, hat, -⟩ := rtPostRel_unview hpost
  obtain ⟨H, h1, h2, h3, h4⟩ := hSh hat
  have lim : ∀ {p}, Limbo V σ0 H0 m0 F0 p → Hq p := fun hp ↦ (h4.held _).mpr (.inr hp)
  have fb : ∀ {p}, (∃ b, F0 b ∧ InRange b.1 b.2 p) → Src0 V σ0 H0 m0 F0 p := fun ⟨b, hb, hin⟩ ↦ .inr (.inr ⟨b, .inl hb, hin⟩)
  -- a byte that the walk sees as heap at the entry
  have heap : ∀ {p}, Source (view σ0 (HeldMem σ0 H0) fun _ ↦ False) m0 F0 p → ¬ Hq p → Src0 V σ0 H0 m0 F0 p := fun {p} hp hn ↦ by
    rcases hp with hp | hp | hp
    · exact src0_of_heap (d := d) h4 (.inl hp) h0.apart hn
    · exact .inr (.inl hp)
    · exact fb hp
  have old : ∀ {b}, b ∈ (view r Hq fun _ ↦ False).live → b ∈ r.live ∧ ¬ Meets Hq b := fun hb ↦ mem_view.mp hb
  have own : ∀ p, r.own p → Src0 V σ0 H0 m0 F0 p := fun p hp ↦ heap (hown p (.inl hp)) fun hx ↦ (h3 p hx).2.1 hp
  have hla := hc.2.2.1
  -- what the walk sees as the runtime's at the entry, taken apart
  have held0 : ∀ {p}, (view σ0 (HeldMem σ0 H0) fun _ ↦ False).own p → σ0.own p ∨ HeldMem σ0 H0 p := fun hp ↦
    hp.imp_right fun hp ↦ (heldMem_idem h0.apart _).mp (hp.resolve_right id)
  refine ⟨r, H, {
    post := ⟨⟨hc.1.1, fun p hp hm ↦ ?_⟩, hc.2.1, hla, fun p hp ↦ ?_, fun p hp ↦ ?_, hc.2.2.2.2.2⟩
    own := own
    live := fun b hb ↦ ?_
    keeps := fun b hb hn ↦ ?_
    df := hdf
    hole := hhole
    state := h1
    grow := h4.grow
    next := h4.writes
    nextFrees := h4.frees }, fun b hb ↦ ⟨(old hb).1, fun ⟨q, hq, hin⟩ ↦ (old hb).2 ⟨q, (h4.held q).mpr (.inl (.inl hq)), hin⟩,
      fun i hi hx ↦ heap hx fun hq ↦ (old hb).2 ⟨_, hq, inRange_add hi⟩⟩, Hq, hat⟩
  · -- data memory that the function could not get stays
    have hns : ¬ Src0 V σ0 H0 m0 F0 p := fun hx ↦ hx.elim (fun hx ↦ hp (.inl hx)) fun hx ↦
      hx.elim (fun hx ↦ isNone_absurd hm hx) fun hx ↦ hp (.inr hx)
    by_cases hh : HeldMem σ0 H0 p
    · exact (h3 p (lim ⟨hh, hns⟩)).1
    · refine hpost.1.2 p (fun hx ↦ hx.elim (fun hx ↦ (held0 hx).elim (fun hx ↦ hp (.inl hx)) hh) fun hx ↦ hns (fb (hRel p hx))) hm
  · -- a byte that the function could not get and that is not named keeps its value
    have hns : ¬ Src0 V σ0 H0 m0 F0 p := fun hx ↦ hx.elim (fun hx ↦ hp (.inl hx)) fun hx ↦
      hx.elim (fun hx ↦ hp (.inr (.inr (.inr hx)))) fun ⟨b, hb, hin⟩ ↦ hp (.inr (.inr (.inl (.inr (.inr ⟨b, hb, hin⟩)))))
    by_cases hh : HeldMem σ0 H0 p
    · exact h4.same p ⟨hh, hns⟩ fun hw ↦ hp (.inr (.inr (.inl (.inr (.inl hw)))))
    · refine hpost.frame p fun hx ↦ ?_
      rcases hx with hx | hx | hx | hx
      · exact (held0 hx).elim (fun hx ↦ hp (.inl hx)) hh
      · exact hp (.inr (.inl hx))
      · exact (hG p hx).elim (fun hx ↦ hp (.inr (.inr (.inl (.inl hx))))) fun hx ↦ hns (fb hx)
      · exact hp (.inr (.inr (.inr hx)))
  · rcases own p hp with hx | hx | ⟨b, hb, hin⟩
    · exact .inl hx
    · exact .inr (.inl hx)
    · exact .inr (.inr (.inr (.inr ⟨b, hb, hin⟩)))
  · by_cases hm : Meets Hq b
    · exact h4.live b hb hm
    · refine (hlive b (mem_view.mpr ⟨hb, hm⟩)).imp (fun hx ↦ (mem_view.mp hx).1) fun hx i hi ↦ heap (hx i hi) fun hq ↦ ?_
      exact hm ⟨_, hq, inRange_add hi⟩
  · by_cases hm : Meets H0 b
    · exact h4.keeps b hb hm hn
    · exact (old (hkeeps b (mem_view.mpr ⟨hb, fun hx ↦ hm ((heldMem_held h0.apart hb).mp hx)⟩) fun hx ↦ hn (.inl hx))).1

/-- The history that `execute_once`'s call owes: its own blocks are the `Vec`'s buffer. -/
theorem ExecuteOncePre.histPre {Z : BitVec 64 → Prop} {σz : RtState} {mz : MachineData} {PR : ProgramRepr} {σ : RtState} {H : BitVec 64 → Prop} {x : Input}
    {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {seg : Bool} (h : ExecuteOncePre V Z σz mz PR rt S σ H x program bl seg m) :
    HistPre V σ H m (· ∈ onceBuf m) :=
  ⟨h.shared.1, h.rt.2.2.1, fun b hb ↦ ⟨(h.buf b hb).1, (h.buf b hb).2.1⟩⟩

/-- **`execute_once`'s precondition with the history.** -/
theorem ExecuteOncePre.hist {Z : BitVec 64 → Prop} {σz : RtState} {mz : MachineData} {PR : ProgramRepr} {σ : RtState} {H : BitVec 64 → Prop} {x : Input}
    {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {seg : Bool} (hV : VStable V)
    (h : ExecuteOncePre V Z σz mz PR rt S σ H x program bl seg m) :
    ExecuteOncePre (histVocab V hV σ H m (· ∈ onceBuf m) h.histPre) Z σz mz PR rt S σ (HeldMem σ H) x program bl seg m := by
  have hla := h.rt.2.2.1
  exact { h with
    buf := fun b hb ↦ ⟨(h.buf b hb).1, fun hm ↦ (h.buf b hb).2.1 ((heldMem_held hla (h.buf b hb).1).mp hm), (h.buf b hb).2.2⟩
    shared := ⟨hist_entry h.histPre h.rt.2.2.2.2.1.2.1, fun p hp ↦ h.shared.2 p ((heldMem_idem hla p).mp hp)⟩
    inputs := ⟨fun b hb hm ↦ h.inputs.1 b hb ((heldMem_held hla (h.blLive b hb)).mp hm), by
      obtain ⟨wbl, hw, hx⟩ := h.inputs.2
      exact ⟨wbl, hw, fun b hb ↦ ⟨(hx b hb).1, fun hm ↦ (hx b hb).2.1 ((heldMem_held hla (hx b hb).1).mp hm), (hx b hb).2.2⟩⟩⟩
    held := fun q hq ↦ h.held q ((heldMem_idem hla q).mp hq) }

#guard_axioms hist_end
#guard_axioms ExecuteOncePre.hist

end

end

end ProverAsm.Contract.Prove.EntryImage
