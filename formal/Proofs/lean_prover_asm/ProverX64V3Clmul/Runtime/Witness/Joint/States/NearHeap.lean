module

public import ProverX64V3Clmul.Runtime.Witness.Joint.States.Near
public import ProverX64V3Clmul.Runtime.Witness.Joint.CommitPost
import ProverAsm.Heavy

/-!
# Live blocks of the library's heap, by their sizes

`near_heap`: the library's `malloc` has handed out blocks of the sizes `ns`, one after the other, to the two-thread state `sT` of `TwoState.lean`; the blocks hold the bytes `cs`. That memory is `Near`.
`blocksFrom` computes the blocks' addresses.
-/

namespace ProverAsm.Witness.TwoState

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime XmssAsm.Witness
open ProverAsm.Runtime.LibcWitness
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve
open ProverAsm.Witness.WarmProve
open ProverAsm.Witness.EntryLoaded (nat_ofNat nat_add)
open ProverAsm.Witness.Commit (Ent storeAll LayOk holdsAt_storeAll)
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

/-- The blocks that `malloc` hands out for the sizes, from the bump value `h` on. -/
def blocksFrom : Nat → List Nat → List (BitVec 64 × Nat)
  | _, [] => []
  | h, n :: ns => (BitVec.ofNat 64 (h + 16), n) :: blocksFrom (bumpNext h n) ns

/-- The bump value after them. -/
def endFrom : Nat → List Nat → Nat
  | h, [] => h
  | h, n :: ns => endFrom (bumpNext h n) ns

/-- The runtime's state after them. -/
def grants : RtState → Nat → List Nat → RtState
  | σ, _, [] => σ
  | σ, h, n :: ns => grants (grant σ (BitVec.ofNat 64 (h + 16)) n) (bumpNext h n) ns

/-- What the allocations write. -/
def grantsEnts : Nat → List Nat → List Ent
  | _, [] => []
  | h, n :: ns => grantEnts h n ++ grantsEnts (bumpNext h n) ns

/-- The first bump value of the blocks: after the block at `qT`. -/
abbrev heapFrom : Nat := 0x10000510

/-- The blocks of the sizes, the last one first. -/
def heapBlocks (ns : List Nat) : List (BitVec 64 × Nat) := (blocksFrom heapFrom ns).reverse

/-- The runtime's state with them. -/
def heapState (ns : List Nat) : RtState := grants sT heapFrom ns

/-- The memory without its lowest 8 bytes. -/
def noLow (d : DataMem) : DataMem :=
  (((((((d.erase 0).erase 1).erase 2).erase 3).erase 4).erase 5).erase 6).erase 7

section
variable [Kraken.Labels] [End]

/-- **The memory**: the call's data `es`, and the heap's blocks with the bytes `cs`. -/
def heapMem (G C : Label → Nat) (es : List Ent) (ns : List Nat) (cs : List Ent) : DataMem :=
  noLow (storeAll (storeAll (dT G C es) (grantsEnts heapFrom ns)) cs)

end

end

public section

theorem noLow_get (d : DataMem) (q : BitVec 64) : (noLow d).get? q = if q.toNat < 8 then none else d.get? q := by
  have key : ∀ (d : DataMem) (k : BitVec 64), (d.erase k).get? q = if k = q then none else d.get? q := fun d k ↦ by
    simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_erase, beq_iff_eq]
  unfold noLow
  simp only [key]
  by_cases h : q.toNat < 8
  · rw [ite_eq_left h]
    have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 := by bv_omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · rw [ite_eq_right h]
    have ne : ∀ k : BitVec 64, k.toNat < 8 → k ≠ q := fun k hk e ↦ h (e ▸ hk)
    rw [ite_eq_right (ne _ (by decide)), ite_eq_right (ne _ (by decide)), ite_eq_right (ne _ (by decide)), ite_eq_right (ne _ (by decide)),
      ite_eq_right (ne _ (by decide)), ite_eq_right (ne _ (by decide)), ite_eq_right (ne _ (by decide)), ite_eq_right (ne _ (by decide))]

theorem endFrom_ge : ∀ (ns : List Nat) (h : Nat), h ≤ endFrom h ns
  | [], _ => Nat.le_refl _
  | n :: ns, h => Nat.le_trans (by have := lt_bumpNext h n; omega) (endFrom_ge ns (bumpNext h n))

theorem next_ge (h n : Nat) : h + 16 + n ≤ bumpNext h n := by
  unfold bumpNext
  omega

theorem blocks_place : ∀ (ns : List Nat) (h : Nat), endFrom h ns < 2 ^ 64 → ∀ b ∈ blocksFrom h ns,
    h + 16 ≤ b.1.toNat ∧ b.1.toNat + b.2 ≤ endFrom h ns
  | [], _, _, _, hb => absurd hb List.not_mem_nil
  | n :: ns, h, he, b, hb => by
    have h1 := next_ge h n
    have h2 := endFrom_ge ns (bumpNext h n)
    have he : endFrom (bumpNext h n) ns < 2 ^ 64 := he
    show _ ∧ _ ≤ endFrom (bumpNext h n) ns
    rcases List.mem_cons.mp hb with rfl | hb
    · dsimp only
      rw [nat_ofNat (by omega)]
      omega
    · have := blocks_place ns (bumpNext h n) he b hb
      omega

theorem grants_live : ∀ (ns : List Nat) (σ : RtState) (h : Nat), (grants σ h ns).live = (blocksFrom h ns).reverse ++ σ.live
  | [], _, _ => rfl
  | n :: ns, σ, h => by
    show (grants _ _ ns).live = ((_, n) :: blocksFrom _ ns).reverse ++ _
    rw [grants_live ns, List.reverse_cons, List.append_assoc]
    rfl

theorem grants_own {q : BitVec 64} : ∀ (ns : List Nat) (σ : RtState) (h : Nat), (grants σ h ns).own q → σ.own q
  | [], _, _, hq => hq
  | _ :: ns, _, _, hq => (grants_own ns _ _ hq).1

theorem grants_threads : ∀ (ns : List Nat) (σ : RtState) (h : Nat), SameThreads σ (grants σ h ns)
  | [], _, _ => ⟨rfl, rfl⟩
  | _ :: ns, _, _ => grants_threads ns _ _

theorem grantsEnts_place : ∀ (ns : List Nat) (h : Nat), 0x10000010 ≤ h → endFrom h ns < 2 ^ 64 → ∀ e ∈ grantsEnts h ns,
    e.2.2.length = e.2.1 ∧ e.2.1 = 8 ∧ (e.1.toNat = 0x10000000 ∨ h ≤ e.1.toNat ∧ e.1.toNat + 8 ≤ endFrom h ns)
  | [], _, _, _, _, hb => absurd hb List.not_mem_nil
  | n :: ns, h, hl, he, e, hb => by
    have h1 := next_ge h n
    have h2 := endFrom_ge ns (bumpNext h n)
    have he : endFrom (bumpNext h n) ns < 2 ^ 64 := he
    show _ ∧ _ ∧ (_ ∨ _ ∧ _ ≤ endFrom (bumpNext h n) ns)
    rcases List.mem_append.mp hb with hb | hb
    · simp only [grantEnts, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact ⟨NativeRustc.length_wordBytes _, rfl, .inl rfl⟩
      · refine ⟨NativeRustc.length_wordBytes _, rfl, .inr ?_⟩
        dsimp only
        rw [nat_ofNat (by omega)]
        omega
    · obtain ⟨p1, p2, p3⟩ := grantsEnts_place ns (bumpNext h n) (by omega) he e hb
      exact ⟨p1, p2, p3.imp_right fun p ↦ ⟨by omega, p.2⟩⟩

section
variable [Kraken.Labels] {G C : Label → Nat} {es : List Ent}

/-- **The allocations**, one after the other. -/
theorem HeapAt.steps : ∀ (ns : List Nat) {σ : RtState} {d : DataMem} {h : Nat}, HeapAt σ d h → (∀ n ∈ ns, 0 < n) → endFrom h ns ≤ 0x1fffffe0 →
    HeapAt (grants σ h ns) (storeAll d (grantsEnts h ns)) (endFrom h ns)
  | [], _, _, _, H, _, _ => H
  | n :: ns, _, _, h, H, h0, he => by
    have h1 := next_ge h n
    have h2 := endFrom_ge ns (bumpNext h n)
    have he : endFrom (bumpNext h n) ns ≤ 0x1fffffe0 := he
    have H' := H.step (h0 n List.mem_cons_self) (by omega) rfl
    have := HeapAt.steps ns H' (fun k hk ↦ h0 k (List.mem_cons_of_mem _ hk)) he
    show HeapAt (grants _ _ ns) (storeAll _ (grantEnts h n ++ grantsEnts _ ns)) _
    rw [storeAll_append]
    exact this

variable [End]

theorem heap_start_es (hF : HostFacts G C) (hD : Data es) : HeapAt sT (dT G C es) 0x10000510 := by
  obtain ⟨⟨h, hi⟩, h2, h3⟩ := rtAt hF hD
  have hb : ProverAsm.Runtime.WordAt (dT G C es) bumpW 8 0x10000510 := (alloc_ok hF).2.bump.of_agree fun i hi ↦
    dT_heap hD fun ha ↦ by
      have e : (bumpW + BitVec.ofNat 64 i).toNat = 0x10000000 + i := nat_add (A := 0x10000000) (by omega)
      unfold Area at ha
      omega
  have e : h = 0x10000510 := hi.bump.2.symm.trans hb.2
  subst e
  exact ⟨hi, h2, h3⟩

/-- **The state with live blocks is `Near`**, for the library's runtime with any budget, or for one whose invariant follows from the heap's and from the unmapped bytes; the blocks hold their bytes. -/
theorem near_heap {rt : Runtime} {ns : List Nat} {cs : List Ent} (hF : HostFacts G C) (hD : Data es) (h0 : ∀ n ∈ ns, 0 < n) (he : endFrom heapFrom ns ≤ 0x1fffffe0)
    (hlen : ∀ e ∈ cs, e.2.2.length = e.2.1) (hlay : LayOk (cs.map fun e ↦ (e.1, e.2.1)))
    (hin : ∀ e ∈ cs, ∃ b ∈ blocksFrom heapFrom ns, b.1.toNat ≤ e.1.toNat ∧ e.1.toNat + e.2.1 ≤ b.1.toNat + b.2)
    (hrt : ∀ σ d h, HeapInv σ d h → (∀ q, Far q → (d.get? q).isNone) → rt.Inv σ d) :
    Near G C es rt (heapBlocks ns) (heapState ns) (heapMem G C es ns cs) ∧ ∀ e ∈ cs, HoldsAt (heapMem G C es ns cs) e.1 e.2.2 := by
  have H := (heap_start_es (G := G) (C := C) hF hD).steps ns h0 he
  generalize hd1 : storeAll (dT G C es) (grantsEnts heapFrom ns) = d1 at H
  have hm : heapMem G C es ns cs = noLow (storeAll d1 cs) := by rw [← hd1]; rfl
  rw [hm]
  have hlt : endFrom heapFrom ns < 2 ^ 64 := by omega
  have hf : heapFrom = 0x10000510 := rfl
  have hbl := blocks_place ns heapFrom hlt
  have hge := endFrom_ge ns heapFrom
  have hgp := grantsEnts_place ns heapFrom (by decide) hlt
  have hcp : ∀ e ∈ cs, 0x10000520 ≤ e.1.toNat ∧ e.1.toNat + e.2.1 ≤ 0x1fffffe0 := fun e h ↦ by
    obtain ⟨b, hb, h1, h2⟩ := hin e h
    have := hbl b hb
    omega
  have hls : ∀ b ∈ (heapState ns).live, 0x10000080 ≤ b.1.toNat ∨ b.2 = 0 := fun b hb ↦ by
    have hb : b ∈ (grants sT heapFrom ns).live := hb
    rw [grants_live] at hb
    rcases List.mem_append.mp hb with hb | hb
    · have := hbl b (List.mem_reverse.mp hb)
      omega
    · by_cases h : b.2 = 0
      · exact .inr h
      · have := live_at hb (q := b.1) (by unfold InRange; rw [BitVec.sub_self]; exact Nat.pos_of_ne_zero h)
        omega
  -- The three memories.
  have g1 : ∀ q : BitVec 64, ¬ (0x10000000 ≤ q.toNat ∧ q.toNat < 0x10000008) → ¬ (0x10000510 ≤ q.toNat ∧ q.toNat < 0x1fffffe0) →
      d1.get? q = (dT G C es).get? q := fun q h1 h2 ↦ by
    rw [← hd1]
    refine storeAll_off fun e h ↦ ?_
    obtain ⟨p1, p2, p3⟩ := hgp e h
    exact ⟨p1, by omega, by omega⟩
  have g2 : ∀ q : BitVec 64, ¬ (0x10000520 ≤ q.toNat ∧ q.toNat < 0x1fffffe0) → (storeAll d1 cs).get? q = d1.get? q := fun q h1 ↦
    storeAll_off fun e h ↦ by
      have := hcp e h
      exact ⟨hlen e h, by omega, by omega⟩
  have g3 : ∀ q : BitVec 64, 8 ≤ q.toNat → (noLow (storeAll d1 cs)).get? q = (storeAll d1 cs).get? q := fun q h ↦ by
    rw [noLow_get, ite_eq_right (by omega)]
  have k1 : Kept (dT G C es) d1 := by
    rw [← hd1]
    exact storeAll_kept _ _ fun e h ↦ by
      obtain ⟨p1, p2, -⟩ := hgp e h
      omega
  have k2 : Kept d1 (storeAll d1 cs) := storeAll_kept _ _ fun e h ↦ by
    have := hcp e h
    have := hlen e h
    omega
  have some : ∀ q : BitVec 64, 8 ≤ q.toNat → q.toNat < 0x40001000 → ((noLow (storeAll d1 cs)).get? q).isSome := fun q h1 h2 ↦ by
    rw [g3 q h1]
    exact k2 q (k1 q (dT_some hD h2))
  have low : ∀ q : BitVec 64, q.toNat < 8 → ((noLow (storeAll d1 cs)).get? q).isNone := fun q h ↦ by
    rw [noLow_get, ite_eq_left h]
    rfl
  have top : ∀ q : BitVec 64, 0x40001000 ≤ q.toNat → ((noLow (storeAll d1 cs)).get? q).isNone := fun q h ↦ by
    rw [g3 q (by omega), g2 q (by omega), g1 q (by omega) (by omega), dT_none hD h]
    rfl
  have hown : ∀ q, (heapState ns).own q → sT.own q := fun q h ↦ grants_own ns _ _ h
  have hsame : ∀ q, (heapState ns).own q → (noLow (storeAll d1 cs)).get? q = d1.get? q := fun q hq ↦ by
    have hr := (own_at (hown q hq)).1
    rw [g3 q (by omega)]
    refine storeAll_off fun e h ↦ ?_
    have h1 := hcp e h
    refine ⟨hlen e h, by omega, ?_⟩
    by_contra hx
    obtain ⟨b, hb, h2, h3⟩ := hin e h
    have hbm : b ∈ (heapState ns).live := by
      show b ∈ (grants sT heapFrom ns).live
      rw [grants_live]
      exact List.mem_append_left _ (List.mem_reverse.mpr hb)
    have hlb := hbl b hb
    have e1 : b.1 + BitVec.ofNat 64 (q.toNat - b.1.toNat) = q := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    exact H.2.1.1 b hbm (q.toNat - b.1.toNat) (by omega) (by rw [e1]; exact hq)
  have hinv : HeapInv (heapState ns) (noLow (storeAll d1 cs)) (endFrom heapFrom ns) := H.1.frame hsame
  refine ⟨⟨hD, some, low, top, fun q hq ↦ ?_, fun q h ↦ .inl (hown q h), grants_threads ns _ _, grants_live ns _ _, fun b hb ↦ ?_, hrt _ _ _ hinv fun q hq ↦ hq.elim (low q) (top q),
    ⟨H.2.1.1, H.2.1.2.1, fun b hb ↦ ⟨fun i hi ↦ ?_, (H.2.1.2.2 b hb).2⟩⟩, GotSlots.frame H.2.2 fun l hl i hi ↦ ?_⟩, fun e h i hi ↦ ?_⟩
  · unfold Zone at hq
    rw [g3 q (by omega), g2 q (by omega), g1 q (by omega) (by omega)]
  · have := hbl b (List.mem_reverse.mp hb)
    omega
  · have h1 := (hls b hb).resolve_right (by omega)
    have h2 := (H.2.1.2.2 b hb).2.1
    unfold NoWrap at h2
    have h3 : (b.1 + BitVec.ofNat 64 i).toNat = b.1.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [g3 _ (by omega)]
    exact k2 _ ((H.2.1.2.2 b hb).1 i hi)
  · obtain ⟨e, h1, h2⟩ := hF.slot l (List.mem_append_right _ hl)
    have h3 : (gotAddr l + BitVec.ofNat 64 i).toNat = G l + i := by rw [e, nat_add (by omega)]
    rw [g3 _ (by omega), g2 _ (by omega)]
  · have h1 := hcp e h
    have h2 := hlen e h
    have h3 : (e.1 + BitVec.ofNat 64 i).toNat = e.1.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [g3 _ (by omega)]
    exact holdsAt_storeAll cs d1 hlen hlay e h i hi

/-- **The call's data is there.** -/
theorem Near.holds {rt : Runtime} {L : List (BitVec 64 × Nat)} {σ : RtState} {d : DataMem} (hN : Near G C es rt L σ d) :
    ∀ e ∈ es, HoldsAt d e.1 e.2.2 := fun e h i hi ↦ by
  have h1 := hN.data.area e h
  have h2 := hN.data.len e h
  have h3 : (e.1 + BitVec.ofNat 64 i).toNat = e.1.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine (hN.same _ ?_).trans (dT_holds hN.data e h i hi)
  unfold Zone
  omega

end

end

#guard_axioms near_heap

end ProverAsm.Witness.TwoState
