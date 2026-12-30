module

public import Bridge.ProverAsm.Statement.Runtime
public import ProverAsm.Runtime.Bytes
public import ProverAsm.Runtime.Ranges
public import ProverAsm.Runtime.RtTail
public import ProverAsm.Runtime.X64.OnceState

/-!
# The premises of `TOPOLOGY`'s setup, as its proof uses them

`TopologyInitSpec` asks for the statics that the setup writes as one list (`topoStatics`), and for the image facts
(`RandomInit`, `TopoImage`). The proof takes them apart: `KEYS`, `hashmap_random_keys`' statics (`HrkStatics`), and the
two statics of std that others share (`stdStatics`). `TopoKeys` is all of it, and `TopoKeys.of_ready` gives it from the
contract's premises.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- `KEYS` (the hash's keys) in the thread's block of thread-local storage at `tb`. -/
def hashKeysCell [Kraken.Labels] (tb : BitVec 64) : BitVec 64 := tb + addrOf keysDtpoffLabel

/-- Its size. -/
def keysBytes : Nat := 24

/-- The bytes `hrkWrites` names mapped, not wrapping, off the stack `S` and none of the runtime's memory. -/
def HrkStatics [Kraken.Labels] (S : Nat) (σ : RtState) (m : MachineData) : Prop :=
  ∀ r ∈ hrkWrites, Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2 ∧
    ∀ i < r.2, ¬ scratchRet m S (r.1 + BitVec.ofNat 64 i) ∧ ¬ σ.own (r.1 + BitVec.ofNat 64 i)

/-- The statics of std that the setup may write besides `hashmap_random_keys`': the environment's lock and `try_statx`'s
state. -/
def stdStatics [Kraken.Labels] (_tb : BitVec 64) : List (BitVec 64 × Nat) :=
  [(addrOf envLockLabel, 12), (addrOf statxStateLabel, 1)]

/-- A byte of one of them. -/
def StdStatic [Kraken.Labels] (tb p : BitVec 64) : Prop := ∃ r ∈ stdStatics tb, InRange r.1 r.2 p

/-- They are data memory in no GOT slot of the runtime's, pairwise apart, off the stack, the runtime's memory and `R`. -/
def StdReady [Kraken.Labels] (S : Nat) (σ : RtState) (tb : BitVec 64) (R : BitVec 64 → Prop) (m : MachineData) :
    Prop :=
  (∀ r ∈ stdStatics tb, Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2 ∧ GotApart r.1 r.2) ∧
    (stdStatics tb).Pairwise (fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) ∧
    ∀ p, StdStatic tb p → ¬ scratchRet m S p ∧ ¬ σ.own p ∧ ¬ R p

/-- **The facts of the image and the statics** that the setup and `perf_cores` share: `KEYS` is the program's, apart from
all else; `hashmap_random_keys`' statics and constants; the statics of std; what the setup only reads. -/
def TopoKeys [Kraken.Labels] (S : Nat) (σ : RtState) (tb : BitVec 64) (m : MachineData) : Prop :=
  Mapped m.dmem (hashKeysCell tb) keysBytes ∧ NoWrap (hashKeysCell tb) keysBytes ∧ GotApart (hashKeysCell tb) keysBytes ∧
    (∀ p, InRange (hashKeysCell tb) keysBytes p → ¬ scratchRet m S p ∧ ¬ σ.own p ∧
      ¬ InRange (addrOf topologyLabel) 24 p ∧ ∀ r ∈ hrkRegions, ¬ InRange r.1 r.2 p) ∧
    HrkStatics S σ m ∧ RandomInit S σ m ∧
    StdReady S σ tb (fun p ↦ InRange (hashKeysCell tb) keysBytes p ∨ ∃ r ∈ hrkRegions, InRange r.1 r.2 p) m ∧
    TopoImage S σ tb m

/-- The bytes that the contract says the setup only reads, by the hash's keys or by name. -/
abbrev TopoOff [Kraken.Labels] (p : BitVec 64) : Prop :=
  InRange (addrOf topologyLabel) 24 p ∨ ∃ r ∈ hrkReads, InRange r.1 r.2 p

end

public section

section
variable [Kraken.Labels] {S : Nat} {σ : RtState} {tb : BitVec 64} {m : MachineData} {p : BitVec 64}

theorem topoStatics_split : topoStatics tb =
    stdStatics tb ++ (hashKeysCell tb, keysBytes) :: ((Kraken.label! hrkOsFunctions).toBitVec, 8) :: getrandomStatics := rfl

theorem mem_std {r : BitVec 64 × Nat} (h : r ∈ stdStatics tb) : r ∈ topoStatics tb := by
  rw [topoStatics_split]; exact List.mem_append_left _ h

theorem mem_keys : (hashKeysCell tb, keysBytes) ∈ topoStatics tb := by
  rw [topoStatics_split]; exact List.mem_append_right _ List.mem_cons_self

theorem mem_hrk {r : BitVec 64 × Nat} (h : r ∈ hrkWrites) : r ∈ topoStatics tb := by
  rw [topoStatics_split]
  refine List.mem_append_right _ (List.mem_cons_of_mem _ ?_)
  rcases List.mem_append.mp h with h | h
  · exact List.mem_cons_of_mem _ h
  · rw [List.mem_singleton] at h
    subst h
    exact List.mem_cons_self

omit [Kraken.Labels] in
/-- A byte of one of two regions apart is none of the other. -/
theorem apart_not {a b : BitVec 64 × Nat} (ha : NoWrap a.1 a.2) (hb : NoWrap b.1 b.2) (h : Apart a.1 a.2 b.1 b.2)
    (hp : InRange a.1 a.2 p) : ¬ InRange b.1 b.2 p := fun hq ↦ by
  unfold NoWrap at ha hb
  unfold Apart at h
  unfold InRange at hp hq
  bv_omega

/-- **The proof's premises, from the contract's.** -/
theorem TopoKeys.of_ready (h : StaticsReady S σ (topoStatics tb) TopoOff m) (hr : RandomInit S σ m)
    (hi : TopoImage S σ tb m) : TopoKeys S σ tb m := by
  obtain ⟨h1, h2, h3⟩ := h
  have h2' := h2
  rw [topoStatics_split, List.pairwise_append] at h2'
  obtain ⟨p1, p2, p3⟩ := h2'
  have q2 := (List.pairwise_cons.mp p2).1
  have hin : ∀ {w : BitVec 64 × Nat}, w ∈ hrkWrites →
      w ∈ ((Kraken.label! hrkOsFunctions).toBitVec, 8) :: getrandomStatics := fun {w} hw ↦ by
    rcases List.mem_append.mp hw with hw | hw
    · exact List.mem_cons_of_mem _ hw
    · rw [List.mem_singleton] at hw
      subst hw
      exact List.mem_cons_self
  have off : ∀ r ∈ topoStatics tb, (∀ w ∈ hrkWrites, Apart r.1 r.2 w.1 w.2) → ∀ p, InRange r.1 r.2 p →
      ∀ q ∈ hrkRegions, ¬ InRange q.1 q.2 p := fun r hr' hw p hp q hq ↦ by
    rcases List.mem_append.mp hq with hq | hq
    · exact apart_not (h1 r hr').2.1 (h1 q (mem_hrk hq)).2.1 (hw q hq) hp
    · exact fun hin ↦ (h3 r hr' p hp).2.2 (.inr ⟨q, hq, hin⟩)
  have hk := h1 _ (mem_keys (tb := tb))
  refine ⟨hk.1, hk.2.1, hk.2.2, fun p hp ↦ ?_, fun r hm ↦ ?_, hr, ⟨fun r hm ↦ h1 r (mem_std hm), p1, ?_⟩, hi⟩
  · obtain ⟨a, b, c⟩ := h3 _ mem_keys p hp
    exact ⟨a, b, fun h ↦ c (.inl h), off _ mem_keys (fun w hw ↦ q2 w (hin hw)) p hp⟩
  · obtain ⟨a, b, -⟩ := h1 r (mem_hrk hm)
    exact ⟨a, b, fun i hi ↦ by
      have h := h3 r (mem_hrk hm) (r.1 + BitVec.ofNat 64 i) (by unfold NoWrap at b; unfold InRange; bv_omega)
      exact ⟨h.1, h.2.1⟩⟩
  · rintro p ⟨r, hm, hp⟩
    obtain ⟨a, b, -⟩ := h3 r (mem_std hm) p hp
    refine ⟨a, b, fun h ↦ h.elim (fun h ↦ ?_) fun ⟨q, hq, h⟩ ↦
      off r (mem_std hm) (fun w hw ↦ p3 r hm w (List.mem_cons_of_mem _ (hin hw))) p hp q hq h⟩
    exact apart_not (h1 r (mem_std hm)).2.1 hk.2.1 (p3 r hm _ List.mem_cons_self) hp h

end

end

end ProverAsm.Runtime
