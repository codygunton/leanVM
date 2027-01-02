module

public import ProverAsm.Runtime.SharedRt
public import ProverAsm.Runtime.LibcWitness.HeapAlloc
public import ProverAsm.Runtime.LibcWitness.LateStart
public import ProverX64V3Clmul.Execute.SegRun.Frame

/-!
# Blocks of the witness's heap, and bytes in them

A state built after some allocations needs the heap as the C library leaves it. `granted`: from a heap with the bump
value `h`, the blocks of the sizes `ns`, one after the other, with the library's invariant (`HeapInv`) after the last.
`putAll`: bytes written in regions that are apart. `Granted.now`: with such bytes, and with bytes of the function's frame, the runtime's
state is one that a function has at a point after these allocations (`Fr.RtNow`), for a runtime that sees the shared state (`sharedRt`).
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverX64V3Clmul.Execute.SegRun (Fr)

public section

/-! ## The blocks -/

/-- The bump value after blocks of the sizes `ns`. -/
@[expose] def nexts : Nat → List Nat → Nat
  | h, [] => h
  | h, n :: ns => nexts (bumpNext h n) ns

/-- The blocks. -/
@[expose] def blocksAt : Nat → List Nat → List (BitVec 64 × Nat)
  | _, [] => []
  | h, n :: ns => (BitVec.ofNat 64 (h + 16), n) :: blocksAt (bumpNext h n) ns

/-- **The heap after the blocks `bl`**, from the state `r` in the memory `d`. -/
structure Granted [Host] (r r' : RtState) (d d' : DataMem) (h : Nat) (bl : List (BitVec 64 × Nat)) : Prop where
  inv : HeapInv r' d' h
  apart : LiveApart r' d'
  got : GotSlots r' d'
  live : ∀ b, b ∈ r'.live ↔ b ∈ bl ∨ b ∈ r.live
  own : ∀ p, r'.own p → r.own p
  from' : ∀ b ∈ bl, ∀ i < b.2, r.own (b.1 + BitVec.ofNat 64 i)
  same : SameOutside d d' r.own
  kept : Kept d d'
  unm : ∀ p, (d.get? p).isNone → d'.get? p = d.get? p
  threads : SameThreads r r'

theorem le_nexts : ∀ (ns : List Nat) (h : Nat), h ≤ nexts h ns
  | [], _ => Nat.le_refl _
  | n :: ns, h => Nat.le_trans (by unfold bumpNext; omega) (le_nexts ns (bumpNext h n))

theorem granted [Host] : ∀ (ns : List Nat) (r : RtState) (d : DataMem) (h : Nat), HeapInv r d h → LiveApart r d → GotSlots r d →
    (∀ n ∈ ns, 0 < n) → nexts h ns ≤ 0x1fffff00 → ∃ r' d', Granted r r' d d' (nexts h ns) (blocksAt h ns)
  | [], r, d, h, hi, hl, hg, _, _ => ⟨r, d, hi, hl, hg, fun b ↦ (by simp [blocksAt]), fun _ h ↦ h, fun b hb ↦ (by cases hb), fun _ _ ↦ rfl, fun _ h ↦ h, fun _ _ ↦ rfl, rfl, rfl⟩
  | n :: ns, r, d, h, hi, hl, hg, h0, hn => by
    have hle : bumpNext h n ≤ 0x1fffff00 := Nat.le_trans (le_nexts ns _) hn
    have hle' : h + 16 + n ≤ bumpNext h n := by unfold bumpNext; omega
    have hlo : 0x10000010 ≤ h := hi.lo
    let d1 := writeBytes (writeBytes d (BitVec.ofNat 64 (h + 8)) (fun i ↦ UInt8.ofNat (n / 256 ^ i)) 8) bumpW (fun i ↦ UInt8.ofNat (bumpNext h n / 256 ^ i)) 8
    have hb : bumpW.toNat = 0x10000000 := rfl
    have hh : (BitVec.ofNat 64 (h + 8)).toNat = h + 8 := by rw [BitVec.toNat_ofNat]; omega
    have e0 : ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a := fun a ↦ BitVec.add_zero a
    have w1 : ProverAsm.Runtime.WordAt d1 bumpW 8 (bumpNext h n) := by
      have := wr_word (d := writeBytes d (BitVec.ofNat 64 (h + 8)) (fun i ↦ UInt8.ofNat (n / 256 ^ i)) 8) (a := bumpW) (f := fun i ↦ UInt8.ofNat (bumpNext h n / 256 ^ i))
        (N := 8) (o := 0) (n := 8) (v := bumpNext h n) (by decide) (by decide) (by omega) fun i _ ↦ by rw [Nat.zero_add]
      rwa [e0] at this
    have w2 : ProverAsm.Runtime.WordAt d1 (BitVec.ofNat 64 (h + 8)) 8 n := by
      have := wr_word (d := d) (a := BitVec.ofNat 64 (h + 8)) (f := fun i ↦ UInt8.ofNat (n / 256 ^ i))
        (N := 8) (o := 0) (n := 8) (v := n) (by decide) (by decide) (by omega) fun i _ ↦ by rw [Nat.zero_add]
      rw [e0] at this
      refine this.of_agree fun i hi' ↦ ?_
      rw [get?_writeBytes _ _ _ _ _ (by decide), ite_eq_right]
      have e : (BitVec.ofNat 64 (h + 8) + BitVec.ofNat 64 i).toNat = h + 8 + i := by rw [BitVec.toNat_add, hh, BitVec.toNat_ofNat]; omega
      rw [BitVec.toNat_sub, e, hb]
      omega
    have A := HeapInv.alloc (σ := r) (m := { fsBase := ProverAsm.Runtime.LibcWitness.modelTp, regs := {}, dmem := d }) (d := d1) hi hl hg (h0 n (List.mem_cons_self ..)) (by omega) w1 w2 (fun p h1 h2 ↦ by
      show d1.get? p = d.get? p
      have := p.isLt
      rw [get?_writeBytes _ _ _ _ _ (by decide), ite_eq_right (by rw [BitVec.toNat_sub, hb]; omega), get?_writeBytes _ _ _ _ _ (by decide),
        ite_eq_right (by rw [BitVec.toNat_sub, hh]; omega)]) fun p hp ↦ kept_writeBytes _ _ _ _ p (kept_writeBytes _ _ _ _ p hp)
    obtain ⟨A1, A2⟩ := A
    obtain ⟨r', d', G⟩ := granted ns _ _ _ A2 A1.apart A1.got (fun n h ↦ h0 n (List.mem_cons_of_mem _ h)) hn
    refine ⟨r', d', G.inv, G.apart, G.got, fun b ↦ ?_, fun p hp ↦ (G.own p hp).1, fun b hb i hi' ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ G.kept p (A1.kept p hp),
      fun p hp ↦ (G.unm p (by rw [A1.unm p hp]; exact hp)).trans (A1.unm p hp), G.threads⟩
    · rw [G.live b]
      show b ∈ blocksAt _ ns ∨ b ∈ (BitVec.ofNat 64 (h + 16), n) :: r.live ↔ b ∈ (BitVec.ofNat 64 (h + 16), n) :: blocksAt _ ns ∨ b ∈ r.live
      simp only [List.mem_cons]
      exact ⟨fun h ↦ h.elim (fun h ↦ .inl (.inr h)) (·.elim (fun h ↦ .inl (.inl h)) .inr), fun h ↦ h.elim (·.elim (fun h ↦ .inr (.inl h)) .inl) fun h ↦ .inr (.inr h)⟩
    · rcases List.mem_cons.1 hb with rfl | hb
      · exact A1.own i (Nat.lt_of_lt_of_le hi' (Nat.le_max_left _ _))
      · exact (G.from' b hb i hi').1
    · exact (G.same p fun h ↦ hp h.1).trans (A1.same p hp)

/-! ## Bytes in regions -/

/-- A region's address, its byte count, its bytes. -/
abbrev Put := BitVec 64 × Nat × (Nat → UInt8)

/-- The memory with these bytes. -/
@[expose] def putAll (d : DataMem) : List Put → DataMem
  | [] => d
  | e :: l => putAll (writeBytes d e.1 e.2.2 e.2.1) l

theorem putAll_kept : ∀ (l : List Put) (d : DataMem), Kept d (putAll d l)
  | [], _ => fun _ h ↦ h
  | _ :: l, _ => fun p h ↦ putAll_kept l _ p (kept_writeBytes _ _ _ _ p h)

theorem putAll_out {p : BitVec 64} : ∀ (l : List Put) (d : DataMem), (∀ e ∈ l, e.2.1 ≤ 2 ^ 64 ∧ ¬ InRange e.1 e.2.1 p) → (putAll d l).get? p = d.get? p
  | [], _, _ => rfl
  | e :: l, d, h => by
    obtain ⟨h1, h2⟩ := h e (List.mem_cons_self ..)
    exact (putAll_out l _ fun e he ↦ h e (List.mem_cons_of_mem _ he)).trans (by rw [get?_writeBytes _ _ _ _ _ h1]; exact ite_eq_right h2)

theorem putAll_in : ∀ (l : List Put) (d : DataMem), (∀ e ∈ l, NoWrap e.1 e.2.1) → l.Pairwise (fun a b ↦ ∀ q, InRange a.1 a.2.1 q → ¬ InRange b.1 b.2.1 q) →
    ∀ e ∈ l, ∀ i < e.2.1, (putAll d l).get? (e.1 + BitVec.ofNat 64 i) = some (e.2.2 i)
  | [], _, _, _, _, he, _, _ => by cases he
  | a :: l, d, hn, hp, e, he, i, hi => by
    obtain ⟨p1, p2⟩ := List.pairwise_cons.1 hp
    have hw : ∀ e ∈ a :: l, e.2.1 ≤ 2 ^ 64 := fun e he ↦ by
      have := hn e he
      unfold NoWrap at this
      omega
    rcases List.mem_cons.1 he with rfl | he
    · have hin : InRange e.1 e.2.1 (e.1 + BitVec.ofNat 64 i) := inRange_ofNat hi (hw _ (List.mem_cons_self ..))
      refine (putAll_out l _ fun b hb ↦ ⟨hw b (List.mem_cons_of_mem _ hb), p1 b hb _ hin⟩).trans ?_
      have ei : (e.1 + BitVec.ofNat 64 i - e.1).toNat = i := by
        have := hw _ (List.mem_cons_self ..)
        rw [show e.1 + BitVec.ofNat 64 i - e.1 = BitVec.ofNat 64 i by bv_omega, BitVec.toNat_ofNat]
        omega
      rw [get?_writeBytes _ _ _ _ _ (hw _ (List.mem_cons_self ..)), ei, ite_eq_left hi]
    · exact putAll_in l _ (fun e h ↦ hn e (List.mem_cons_of_mem _ h)) p2 e he i hi

/-! ## The function's runtime -/

/-- **The function's runtime at a point after these blocks**, the memory `d'` of the heap changed only off the runtime's bytes and the GOT slots. The entry's precondition is for the runtime that sees the
shared state, `H` its bytes. -/
theorem Granted.now [Host] {rt : Runtime} {Sh : Shared} {f : Fr} {r r' : RtState} {H : BitVec 64 → Prop} {d' : DataMem} {h : Nat} {bl : List (BitVec 64 × Nat)} {e : MachineData}
    (hw : ∀ σ d, HeapInv σ d h → rt.Inv σ d) (hrt : f.rt = sharedRt rt Sh (fun _ ↦ False) fun _ ↦ True) (hσ : f.σ = view r H fun _ ↦ False) (hs : Sh.At r f.m0.dmem H) (hok : f.Ok)
    (G : Granted r r' f.m0.dmem d' h bl) (hk : Kept d' e.dmem) (ho : ∀ p, r'.own p → e.dmem.get? p = d'.get? p) (hH : ∀ p, H p → e.dmem.get? p = f.m0.dmem.get? p)
    (hg : ∀ l ∈ runtimeSyms, ∀ i < 8, e.dmem.get? (gotAddr l + BitVec.ofNat 64 i) = d'.get? (gotAddr l + BitVec.ofNat 64 i))
    (hun : ∀ p, (f.m0.dmem.get? p).isNone → e.dmem.get? p = f.m0.dmem.get? p) :
    f.RtNow (view r' H fun _ ↦ False) bl e := by
  have off := fun p hp ↦ Sh.off hs p hp
  have hb : ∀ b ∈ bl, ¬ Meets H b := fun b hb ⟨q, hq, hin⟩ ↦ by
    obtain ⟨i, hi, rfl⟩ := range_exists hin
    exact (off _ hq).2.1 (G.from' b hb i hi)
  have hla : LiveApart r' e.dmem := ⟨G.apart.1, G.apart.2.1, fun b hb ↦ ⟨fun i hi ↦ hk _ ((G.apart.2.2 b hb).1 i hi), (G.apart.2.2 b hb).2⟩⟩
  have hgs : GotSlots r' e.dmem := ⟨fun l hl ↦ ⟨(G.got.1 l hl).1.of_agree fun i hi ↦ hg l hl i hi, (G.got.1 l hl).2⟩, G.got.2⟩
  have hs' : Sh.At r' e.dmem H := Sh.step hs G.threads hla hH (fun p hp ho ↦ (off p hp).2.1 (G.own p ho)) (fun b hb _ ↦ (G.live b).2 (.inr hb)) fun b hl ↦
    ((G.live b).1 hl).elim (fun h ↦ .inr (hb b h)) .inl
  have hx : Fixed (fun _ ↦ False) (fun _ ↦ True) r' e.dmem := ⟨fun _ h ↦ h.elim, fun _ _ _ _ ↦ trivial⟩
  have hinv : rt.Inv r' e.dmem := rt.inv_frame r' d' _ (hw _ _ G.inv) ho
  have hv : ∀ p, (view r' H fun _ ↦ False).own p → f.σ.own p := fun p hp ↦ by
    rw [hσ]
    refine hp.imp (G.own p) (·.imp_left fun h ↦ h.imp_right fun ⟨b, hb', hm, hin⟩ ↦ ?_)
    exact ((G.live b).1 hb').elim (fun h ↦ absurd hm (hb b h)) fun h ↦ ⟨b, h, hm, hin⟩
  refine ⟨?_, fun p hp ↦ .inl (hv p hp), fun b ↦ ?_, fun b hb' ↦ ?_, fun p hp hn ↦ ?_, ?_⟩
  · rw [hrt]
    exact ⟨⟨r', H, e.dmem, rfl, hinv, hla, ⟨hs', hx⟩, fun _ _ ↦ rfl⟩, liveApart_view hla hx, gotSlots_view hs' hla hx hgs⟩
  · rw [hσ, mem_view, mem_view, G.live b]
    exact ⟨fun ⟨h1, h2⟩ ↦ h1.imp_right (⟨·, h2⟩), fun h ↦ h.elim (fun h ↦ ⟨.inl h, hb b h⟩) fun h ↦ ⟨.inr h.1, h.2⟩⟩
  · have hl := (G.live b).2 (.inl hb')
    refine ⟨(hla.2.2 b hl).1, (hla.2.2 b hl).2.1, fun i hi ↦ ?_⟩
    have ho1 : f.σ.own (b.1 + BitVec.ofNat 64 i) := by
      rw [hσ]
      exact .inl (G.from' b hb' i hi)
    exact ⟨.inl ho1, (liveApart_view hla hx).1 b (mem_view.2 ⟨hl, hb b hb'⟩) i hi, fun h ↦ hok.2.2.2.1 _ h ho1⟩
  · rw [hun p hn]
    exact hn
  · rw [hσ]
    exact ⟨rfl, rfl⟩

end

end ProverX64V3Clmul.Runtime.Witness.Joint
