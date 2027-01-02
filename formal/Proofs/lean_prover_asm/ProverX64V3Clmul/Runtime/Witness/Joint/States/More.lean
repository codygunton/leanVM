module

public import ProverX64V3Clmul.Runtime.Witness.Joint.States.Heap
public import ProverAsm.Contract.Whir.RecCut
import ProverAsm.Heavy

/-!
# A state in the middle of a call, with two threads

`Heap.lean` has a state at the entry of a call, with the blocks that the model library gave out. A cut in the middle of a call speaks of two states: the entry, and a later one, where the library gave out more
blocks and the call wrote its frame.

- `Grown.more`: from a state `Grown`, the same after more allocations, with data in `Area`, in the old and in the new blocks. `Later` says how the two states differ.
- `Later.kept`: what a cut keeps of its call (`CallKept`), between two such states.

No thread of the pool has run between the two states: the scratches and the pool are as at the entry.
-/

namespace ProverAsm.Witness.HeapState

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime XmssAsm.Witness
open ProverAsm.Runtime.LibcWitness (HeapInv bumpNext rgN rgN')
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve
open ProverAsm.Witness.WarmProve ProverAsm.Witness.TwoState
open ProverAsm.Witness.EntryLoaded (nat_ofNat nat_add)
open ProverAsm.Witness.Commit (Ent storeAll LayOk holdsAt_storeAll)
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (proverStateBytes)
open ProverX64V3Clmul.Runtime.Witness.Joint (Granted granted blocksAt nexts)

@[expose] public section

/-- **From the state `σ`, `d` to a later one**: the library gave out the blocks `new`, and the program wrote only the data `es`. -/
structure Later (σ σ' : RtState) (d d' : DataMem) (new : List (BitVec 64 × Nat)) (es : List Ent) : Prop where
  live : ∀ b ∈ σ.live, b ∈ σ'.live
  fresh : ∀ b ∈ σ'.live, b ∉ σ.live → b ∈ new
  from' : ∀ b ∈ new, ∀ q, InRange b.1 b.2 q → σ.own q
  own : ∀ q, σ'.own q → σ.own q
  threads : SameThreads σ σ'
  kept : Kept d d'
  same : ∀ q, ¬ σ.own q → (∀ e ∈ es, ¬ InRange e.1 e.2.1 q) → d'.get? q = d.get? q

end

public section

section
variable [Kraken.Labels] [End] {G C : Label → Nat} {σ σ' : RtState} {d d' : DataMem} {bl new : List (BitVec 64 × Nat)}

/-- **More blocks, and data.** -/
theorem Grown.more (hF : HostFacts G C) (H : Grown G C σ d bl) {h : Nat} (hi : HeapInv σ d h) {ns : List Nat} {es : List Ent} (h0 : ∀ n ∈ ns, 0 < n) (hn : nexts h ns ≤ 0x1fffff00)
    (hlen : ∀ e ∈ es, e.2.2.length = e.2.1) (hlay : LayOk (es.map fun e ↦ (e.1, e.2.1)))
    (hp : ∀ e ∈ es, (0x20000000 ≤ e.1.toNat ∧ e.1.toNat + e.2.1 ≤ 0x28000000) ∨ ∃ b ∈ blocksAt h ns ++ bl, Within (e.1, e.2.1) b) :
    ∃ σ' d', Grown G C σ' d' (blocksAt h ns ++ bl) ∧ HeapInv σ' d' (nexts h ns) ∧ Later σ σ' d d' (blocksAt h ns) es ∧ ∀ e ∈ es, HoldsAt d' e.1 e.2.2 := by
  obtain ⟨σ', d1, A⟩ := granted ns σ d h hi H.apart H.got h0 hn
  have live : ∀ b, b ∈ σ'.live ↔ b ∈ blocksAt h ns ++ bl ∨ b ∈ sT.live := fun b ↦ by
    rw [A.live b, H.live b, List.mem_append]
    tauto
  have bound : ∀ b ∈ blocksAt h ns ++ bl, b.1.toNat + b.2 ≤ 2 ^ 64 := fun b hb ↦ (A.apart.2.2 b ((live b).2 (.inl hb))).2.1
  have new_own : ∀ b ∈ blocksAt h ns, ∀ q, InRange b.1 b.2 q → σ.own q := fun b hb q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
    exact A.from' b hb i hi
  have block : ∀ b ∈ blocksAt h ns ++ bl, ∀ q, InRange b.1 b.2 q → ¬ σ'.own q ∧ sT.own q := fun b hb q hq ↦ by
    refine ⟨?_, ?_⟩
    · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
      exact A.apart.1 b ((live b).2 (.inl hb)) i hi
    rcases List.mem_append.mp hb with hb' | hb'
    · refine (H.own' q (new_own b hb' q hq)).resolve_right fun hq' ↦ ?_
      obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
      have h1 := (A.apart.2.2 b ((live b).2 (.inl hb))).1 i hi
      have h2 := H.none hq'
      rw [A.unm _ (by rw [h2]; rfl), h2] at h1
      cases h1
    · exact H.from' b hb' q hq
  have ent : ∀ e ∈ es, ∀ q, InRange e.1 e.2.1 q → Area q ∨ ∃ b ∈ blocksAt h ns ++ bl, InRange b.1 b.2 q := fun e he q hq ↦ by
    rcases hp e he with ⟨h1, h2⟩ | ⟨b, hb, h1, h2⟩
    · have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hq
      exact .inl ⟨by omega, by omega⟩
    · have h3 := bound b hb
      dsimp only at h1 h2
      have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hq
      exact .inr ⟨b, hb, (NativeRustcX64.Sym.inRange_iff h3).mpr (by omega)⟩
  have out : ∀ q, (∀ e ∈ es, ¬ InRange e.1 e.2.1 q) → (storeAll d1 es).get? q = d1.get? q := fun q h ↦ ProverAsm.Witness.Commit.get?_storeAll_out q es d1 fun e he i hi e' ↦ h e he (by
    rw [hlen e he] at hi
    exact e' ▸ ProverAsm.Runtime.inRange_add hi)
  have hown' : ∀ q, σ'.own q → sT.own q ∨ 0x40001000 ≤ q.toNat := fun q hq ↦ H.own' q (A.own q hq)
  have hown : ∀ q, σ'.own q → (storeAll d1 es).get? q = d1.get? q := fun q hq ↦ out q fun e he hx ↦ by
    rcases ent e he q hx with h | ⟨b, hb, h⟩
    · have h1 := h.2
      exact free_own hF (.inl h) ((hown' q hq).resolve_right (by omega))
    · exact (block b hb q h).1 hq
  have hk : Kept d1 (storeAll d1 es) := storeAll_kept _ _ fun e he ↦ by
    rw [hlen e he]
    have h1 := hlay.1 (e.1, e.2.1) (List.mem_map.mpr ⟨e, he, rfl⟩)
    dsimp only at h1
    omega
  have hk0 : Kept d (storeAll d1 es) := fun q hq ↦ hk q (A.kept q hq)
  refine ⟨σ', storeAll d1 es, {
    own' := hown'
    threads := ⟨A.threads.1.trans H.threads.1, A.threads.2.trans H.threads.2⟩
    live := live
    apart := ⟨A.apart.1, A.apart.2.1, fun b hb ↦ ⟨fun i hi ↦ hk _ ((A.apart.2.2 b hb).1 i hi), (A.apart.2.2 b hb).2⟩⟩
    got := ⟨fun l hl ↦ ⟨(A.got.1 l hl).1.of_agree fun i hi ↦ out _ fun e he hx ↦ ?_, (A.got.1 l hl).2⟩, A.got.2⟩
    from' := fun b hb q hq ↦ (block b hb q hq).2
    same := fun q hq ha ↦ (out q fun e he hx ↦ ?_).trans ?_
    some := fun q hq ↦ hk0 q (H.some q hq) }, A.inv.frame hown, {
    live := fun b hb ↦ (A.live b).2 (.inr hb)
    fresh := fun b hb hn ↦ ((A.live b).1 hb).resolve_right hn
    from' := new_own
    own := A.own
    threads := A.threads
    kept := hk0
    same := fun q hq he ↦ (out q he).trans (A.same q hq) }, holdsAt_storeAll es d1 hlen hlay⟩
  · obtain ⟨e', -, h⟩ := hF.slot l (List.mem_append_right _ hl)
    have hq : (gotAddr l + BitVec.ofNat 64 i).toNat < 4744 := by
      rw [e', nat_add (by omega)]
      omega
    rcases ent e he _ hx with h | ⟨b, hb, h⟩
    · unfold Area at h
      omega
    · have := own_at (block b hb _ h).2
      omega
  · rcases ent e he q hx with h | ⟨b, hb, h⟩
    · exact ha h
    · exact hq (block b hb q h).2
  · by_cases hb : q.toNat < 0x40001000
    · exact (A.same q fun ho ↦ (H.own' q ho).elim hq (by omega)).trans (H.same q hq ha)
    · have h2 := H.none (by omega : 0x40001000 ≤ q.toNat)
      rw [A.unm q (by rw [h2]; rfl)]
      exact H.same q hq ha

omit [Kraken.Labels] [End] in
/-- The same for runtimes that also own bytes `U`. -/
theorem Later.addOwn {es : List Ent} (L : Later σ σ' d d' new es) (U : BitVec 64 → Prop) :
    Later { σ with own := fun q ↦ σ.own q ∨ U q } { σ' with own := fun q ↦ σ'.own q ∨ U q } d d' new es :=
  ⟨L.live, L.fresh, fun b hb q hq ↦ .inl (L.from' b hb q hq), fun q hq ↦ hq.imp_left (L.own q), L.threads, L.kept, fun q hq he ↦ L.same q (fun h ↦ hq (.inl h)) he⟩

/-- **What a cut keeps of its call**, where the program wrote only data of its stack and of the new blocks. -/
theorem Later.kept_call {es : List Ent} (L : Later σ σ' d d' new es) {bl' : List (BitVec 64 × Nat)} {rt : Runtime} {S lo R f : Nat} {m0 m : MachineData} {ps : BitVec 64} {blocks own : List (BitVec 64 × Nat)}
    (hF : HostFacts G C) (hT : ThreadFacts C) (H : Grown G C σ d bl) (H' : Grown G C σ' d' bl') (hi : rt.Inv σ' d') (h0 : m0.dmem = d) (hm : m.dmem = d') (hs : StackAt m0 S lo R)
    (hes : ∀ e ∈ es, (∀ q, InRange e.1 e.2.1 q → scratch m0 S q) ∨ ∃ b ∈ new, Within (e.1, e.2.1) b) (hbd : ∀ b ∈ new, b.1.toNat + b.2 ≤ 2 ^ 64)
    (hrsp : rspOf m = rspOf m0 - BitVec.ofNat 64 f) (hdf : m.df = false) (hsv : Saved (pushed m0) m0 d')
    (hold : ∀ b ∈ own, b ∈ σ.live → b ∈ blocks) (hown : OwnOk S m0 σ' own) (hpos : ∀ b ∈ own, 0 < b.2) :
    CallKept rt S σ 2 pE wE (tbE 0) cellW (scW C) f blocks ps m0 σ' (scW C).lines own m := by
  have hsm : ∀ q, ¬ σ.own q → ¬ scratch m0 S q → d'.get? q = d.get? q := fun q h1 h2 ↦ L.same q h1 fun e he hq ↦ by
    rcases hes e he with h | ⟨b, hb, h3, h4⟩
    · exact h2 (h q hq)
    · have h5 := hbd b hb
      dsimp only at h3 h4
      have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hq
      exact h1 (L.from' b hb q ((NativeRustcX64.Sym.inRange_iff h5).mpr (by omega)))
  have line : ∀ i q, ¬ InRange (lineBlock ((scW C).lines i)).1 (lineBlock ((scW C).lines i)).2 q := fun _ _ h ↦ Nat.not_lt_zero _ h
  have h6 := hs.room
  have h7 := hs.top
  have h8 := hs.low
  have hR : (rspOf m0).toNat = R := by rw [hs.rsp, nat_ofNat (by omega)]
  refine {
    rsp := hrsp
    df := hdf
    saved := by rw [hm]; exact hsv
    ret := ?_
    run := ⟨[], fun _ h ↦ absurd h List.not_mem_nil, ⟨?_, fun b hb _ _ ↦ L.live b hb, ?_, fun q hq ↦ .inl ?_, fun i _ q hq ↦ absurd hq (line i q), fun b hb hn q hq ↦ .inl (.inl (L.from' b (L.fresh b hb hn) q hq)),
      fun q hq ↦ .inl (L.own q hq), L.threads⟩, ?_⟩
    inTask := by rw [hm]; exact H'.inTask hF hT
    mem := fun q hq ↦ ?_
    old := fun b hb hl ↦ .inl (hold b hb hl)
    offLines := fun b hb hx ↦ ?_
    own := hown }
  · refine ProverAsm.Runtime.LibcWitness.retOf_congr rfl fun q hq ↦ ?_
    have h1 := (NativeRustcX64.Sym.inRange_iff (by rw [hR]; omega)).mp hq
    rw [hR] at h1
    rw [h0]
    refine (congrArg (·.get? q) hm).trans (hsm q (fun ho ↦ free_own hF (.inl ⟨by omega, by omega⟩) ((H.own' q ho).resolve_right (by omega))) fun hq ↦ ?_)
    unfold scratch at hq
    have := (NativeRustcX64.Sym.inRange_iff (by rw [hs.sub]; omega)).mp hq
    rw [hs.sub] at this
    omega
  · rw [hm]
    exact ⟨hi, H'.apart, H'.got⟩
  · rw [hm]
    exact H'.ready hF hT
  · rw [hm] at hq
    rw [h0]
    exact (ProverX64V3Clmul.Runtime.poolMem_congr_of (p := pE) (fun _ _ h ↦ H.array h) q).mpr (H'.pool_back hq)
  · rw [hm, h0]
    exact fun q _ hq ↦ L.kept q hq
  · rw [hm, h0]
    exact hsm q (fun h ↦ hq (.inl (.inr (.inl h)))) fun h ↦ hq (.inl (.inl h))
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    exact absurd (hpos _ hb) (Nat.lt_irrefl 0)

end

end

#guard_axioms Grown.more
#guard_axioms Later.kept_call

end ProverAsm.Witness.HeapState
