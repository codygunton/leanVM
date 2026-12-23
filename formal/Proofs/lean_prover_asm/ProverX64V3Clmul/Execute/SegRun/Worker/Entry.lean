module

public import ProverX64V3Clmul.Execute.SegRun.Worker.Call

/-!
# The segment worker (x86-64): the entry's cut

`entry_at`: the entry's cut (`Worker.Cuts.entry`) holds at the worker's entry: the frame, the
environment's word, the GOT slots of `malloc`, `calloc`, `memcpy` and `free`, and `emptyTable`,
each clean, all but the frame read-only and apart from it.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.SegRun.Args (emptyTableLabel emptyGroupLabel)

@[expose] public section

/-- The entry's label regions: the GOT slots, `emptyTable`. -/
abbrev labs : List (Label × Nat) := gotLabs gotSyms ++ [(emptyTable, 32)]

/-- The entry's ghosts. -/
abbrev gE [Kraken.Labels] {T : Type} (c : Call T) : Nat → BitVec 64 := entryG c.m0 frameSize labs

/-- At the entry: the entry's state. -/
def Pe {T : Type} (c : Call T) (_ : Nat → BitVec 64) (d : MachineData) : Prop := d = c.m0

end

public section

/-- An 8-byte word's bytes, `o` bytes past `a`. -/
theorem word_bytes {d : DataMem} {a v : BitVec 64} {o : Nat} (h : WordAt d (a + BitVec.ofNat 64 o) 8 v.toNat) :
    ∀ i < 8, d.get? (a + BitVec.ofNat 64 (o + i)) = some (Sym.byteOf v i) := fun i hi => by
  rw [← addr_add]
  exact bytes_of_wordAt h i hi

section
variable {T : Type} [Kraken.Labels] {c : Call T}

theorem entry_regions (c : Call T) :
    entry.regions (gE c) = [(c.fr.base, frameSize + 8), (reg c.m0 .rdi, 8), (gotAddr "malloc", 8),
      (gotAddr "calloc", 8), (gotAddr "memcpy", 8), (gotAddr "free", 8),
      (addrOf emptyTableLabel, 32)] := rfl

/-- Each region of the entry's cut is clean. -/
theorem entry_clean (he : c.Entry) {r : Nat} {b : BitVec 64} {n : Nat}
    (hr : (entry.regions (gE c))[r]? = some (b, n)) : c.fr.Clean b n := by
  rw [entry_regions] at hr
  match r, hr with
  | 0, hr => cases hr; exact he.ok.frame_clean
  | 1, hr => cases hr; rw [he.envReg]; exact he.read_clean Call.env_mem
  | 2, hr => cases hr; exact he.ok.got_clean (by decide)
  | 3, hr => cases hr; exact he.ok.got_clean (by decide)
  | 4, hr => cases hr; exact he.ok.got_clean (by decide)
  | 5, hr => cases hr; exact he.ok.got_clean (by decide)
  | 6, hr => cases hr; exact he.read_clean Call.empty_mem

/-- No byte of the entry's cut is the worker's outer memory. -/
theorem entry_out (he : c.Entry) {r : Nat} {b : BitVec 64} {n : Nat}
    (hr : (entry.regions (gE c))[r]? = some (b, n)) {i : Nat} (hi : i < n) :
    ¬c.Out (b + BitVec.ofNat 64 i) := by
  have hrc := entry_clean he hr
  rw [entry_regions] at hr
  refine Call.Entry.not_out hrc hi ?_ ?_ <;>
  match r, hr with
  | 0, hr => cases hr; first | exact he.frame_notW hi | exact he.frame_notTab hi
  | 1, hr => cases hr; rw [he.envReg]; first
      | exact he.read_notW (.inl ⟨_, Call.env_mem, inRange_of_lt _ hi⟩)
      | exact he.read_notTab (.inl ⟨_, Call.env_mem, inRange_of_lt _ hi⟩)
  | 2, hr | 3, hr | 4, hr | 5, hr =>
    cases hr; first | exact he.got_notW (by decide) hi | exact he.got_notTab (by decide) hi
  | 6, hr => cases hr; first
      | exact he.read_notW (.inl ⟨_, Call.empty_mem, inRange_of_lt _ hi⟩)
      | exact he.read_notTab (.inl ⟨_, Call.empty_mem, inRange_of_lt _ hi⟩)

end

variable {T : Type} {c : Call T} [Host] {k : Nat}

/-- **The entry's cut holds at the entry.** -/
theorem entry_at (he : c.Entry) {H : (Nat → BitVec 64) → BitVec 64 → Prop} :
    At2 k c.m0 frameSize c.Out H entry (Pe c) (gE c) ⟨c.m0, Host.addrOf k⟩ := by
  show At2 k c.m0 frameSize c.Out H (Cut2.entry frameSize [(Reg64.rdi.idx, 8)] labs gotWs 0
    (1 :: gotRo 1 gotSyms.length ++ [6])) (Pe c) (gE c) ⟨c.m0, Host.addrOf k⟩
  refine At2.entry2 (P := Pe c) (H := H) (k := k) (m0 := c.m0) (fsz := frameSize) (rest := [(Reg64.rdi.idx, 8)])
    (labs := labs) (lw := gotWs) (ret := 0) (ro := 1 :: gotRo 1 gotSyms.length ++ [6])
    ⟨fun r b n hr => (entry_clean he (by exact hr)).1,
      fun r b n hr => (entry_clean he (by exact hr)).2.1,
      fun r r' b b' n n' hro hne hr hr' => ?_⟩
    (fun w hw i hi => ?_) (fun r b n hr i hi => entry_out he (r := r) (by exact hr) hi) rfl
  · change (entry.regions (gE c))[r]? = _ at hr
    change (entry.regions (gE c))[r']? = _ at hr'
    rw [entry_regions] at hr hr'
    have hro' : r ∉ ([1, 2, 3, 4, 5, 6] : List Nat) := by exact hro
    have f1 := he.read_frame Call.env_mem (Nat.succ_pos _)
    have f6 := he.read_frame Call.empty_mem (Nat.succ_pos _)
    have f2 := he.ok.frame_got (l := "malloc") (by decide)
    have f3 := he.ok.frame_got (l := "calloc") (by decide)
    have f4 := he.ok.frame_got (l := "memcpy") (by decide)
    have f5 := he.ok.frame_got (l := "free") (by decide)
    rw [← he.envReg] at f1
    match r, r', hr, hr' with
    | 0, 0, _, _ => exact absurd rfl hne
    | 0, 1, hr, hr' => cases hr; cases hr'; exact f1
    | 0, 2, hr, hr' => cases hr; cases hr'; exact f2
    | 0, 3, hr, hr' => cases hr; cases hr'; exact f3
    | 0, 4, hr, hr' => cases hr; cases hr'; exact f4
    | 0, 5, hr, hr' => cases hr; cases hr'; exact f5
    | 0, 6, hr, hr' => cases hr; cases hr'; exact f6
    | 1, _, _, _ => exact absurd (by decide) hro'
    | 2, _, _, _ => exact absurd (by decide) hro'
    | 3, _, _, _ => exact absurd (by decide) hro'
    | 4, _, _, _ => exact absurd (by decide) hro'
    | 5, _, _, _ => exact absurd (by decide) hro'
    | 6, _, _, _ => exact absurd (by decide) hro'
  · have hb : ∀ j (hj : j < labs.length),
        ((Cut2.entry frameSize [(Reg64.rdi.idx, 8)] labs gotWs 0
          (1 :: gotRo 1 gotSyms.length ++ [6])).envAt k (entryG c.m0 frameSize labs) c.m0).base
          (2 + j) = (Kraken.Labels.label! labs[j].1).toBitVec := fun j hj =>
      entry_label_base (rest := [(Reg64.rdi.idx, 8)]) hj
    have got : ∀ l ∈ runtimeSyms, ∀ i < 8, c.m0.dmem.get? (gotAddr l + BitVec.ofNat 64 (0 + i)) =
        some (Sym.byteOf (Kraken.label! l).toBitVec i) := fun l hl i hi => by
      rw [Nat.zero_add]; exact bytes_of_wordAt (he.rt.2.2.2.2.1.1 l hl).1 i hi
    have e0 := he.empty
    simp only [gotWs, gotWords, gotSyms, emptyWords, List.mapIdx_cons, List.mapIdx_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hb 0 (by decide)]; exact got "malloc" (by decide) i hi
    · rw [hb 1 (by decide)]; exact got "calloc" (by decide) i hi
    · rw [hb 2 (by decide)]; exact got "memcpy" (by decide) i hi
    · rw [hb 3 (by decide)]; exact got "free" (by decide) i hi
    · rw [hb 4 (by decide)]
      exact word_bytes (o := 0) (by rw [BitVec.add_zero]; exact e0.1) i hi
    · rw [hb 4 (by decide)]
      exact word_bytes (o := 8) (v := BitVec.ofNat 64 0) e0.2.1 i hi
    · rw [hb 4 (by decide)]
      exact word_bytes (o := 16) (v := BitVec.ofNat 64 0) e0.2.2.1 i hi
    · rw [hb 4 (by decide)]
      exact word_bytes (o := 24) (v := BitVec.ofNat 64 0) e0.2.2.2 i hi

end

end ProverX64V3Clmul.Execute.SegRun.Worker
