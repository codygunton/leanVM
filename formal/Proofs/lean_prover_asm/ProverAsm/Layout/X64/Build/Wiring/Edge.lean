module

public import ProverAsm.Layout.X64.Build.Wiring.Calls
public import ProverAsm.Layout.X64.Build.Wiring.Cuts
public import ProverAsm.Layout.X64.Build.Wiring.Bytes
import ProverAsm.Heavy

/-!
# The bus's wiring in `cpu::prove_execution`: from cut to cut

- `Atc.restate`: a cut at the same state with other registers, words and bounds that hold there;
- `Good`, `Run.part`: a range in a live block, for the regions past the static ones;
- `Atc.regions`: a cut at the same state with new regions;
- `Atc.jump`: a walk's leaf at a cut.
-/

namespace ProverAsm.Layout.X64.Wiring

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Runtime.Fragment (fragBase)

@[expose] public section

/-! ## Values -/

theorem add64 (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by simp [BinOp.apply, low, ext]

theorem sub64 (x y : BitVec 64) : BinOp.apply .sub .W64 x y = x - y := by simp [BinOp.apply, low, ext]

theorem and64 (x y : BitVec 64) : BinOp.apply .and .W64 x y = x &&& y := by simp [BinOp.apply, low, ext]

theorem eq64 (x y : BitVec 64) : CmpOp.apply .eq .W64 x y = (x == y) := by simp [CmpOp.apply, low]

/-- Two numbers below `2 ^ 64` with the same word are the same. -/
theorem ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) :
    a = b := by
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

/-- A known word's bytes. -/
theorem word_bytes {d : DataMem} {a : BitVec 64} {o v : Nat} (h : WordAt d (a + BitVec.ofNat 64 o) 8 v)
    (hv : v < 2 ^ 64) (i : Nat) (hi : i < 8) :
    d.get? (a + BitVec.ofNat 64 (o + i)) = some (byteOf (BitVec.ofNat 64 v) i) := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, h.byte hi]
  show some (UInt8.ofNat _) = some (UInt8.ofNat _)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv, Nat.pow_mul]

/-- The word of eight bytes. -/
theorem bytes_word {d : DataMem} {a : BitVec 64} {o v : Nat} (hv : v < 2 ^ 64)
    (h : ∀ i < 8, d.get? (a + BitVec.ofNat 64 (o + i)) = some (byteOf (BitVec.ofNat 64 v) i)) :
    WordAt d (a + BitVec.ofNat 64 o) 8 v :=
  wordAt_of_digits hv fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, h i hi]
    show some (UInt8.ofNat _) = some (UInt8.ofNat _)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv, Nat.pow_mul]

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 σ : RtState} {m0 : MachineData}
  {old new : List (BitVec 64 × Nat)} {txt : List (BitVec 64 × List UInt8)} {A B : Cut2}
  {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState} {rsA' rsB' : List (Nat × Nat)}

/-- **The shape of a cut**: the static regions, then `rs`. -/
structure Shape (A : Cut2) (rs : List (Nat × Nat)) : Prop where
  rs : A.rs = rsS ++ rs
  labels : A.labels = labS
  born : A.born = List.range A.rs.length
  vregs : A.vregs = []
  aliases : A.aliases = []

omit [Host] in
theorem labS_lookup : ∀ p ∈ labS, labS.lookup p.1 = some p.2 := by decide +kernel

/-- **The same state at a cut with other facts**: its registers, words and bounds are those of `A`, or hold. -/
theorem Atc.restate (h : Atc k m0 A g st) (rs : List (Reg64 × Sym)) (ws : List Write) (bs : List (Sym × Nat))
    {xs : List (Nat × Nat)} (hs : Shape A xs)
    (hr : ∀ p ∈ rs, A.S.reg p.1 = some p.2 ∨ st.data.regs.get64 p.1 = p.2.eval (A.envAt k g st.data))
    (hw : ∀ w ∈ ws, w ∈ A.words ∨ ∀ i < w.n, st.data.dmem.get? ((A.envAt k g st.data).base w.r +
      BitVec.ofNat 64 (w.off + i)) = some (byteOf (w.v.eval (A.envAt k g st.data)) i))
    (hb : ∀ q ∈ bs, q ∈ A.bounds ∨ (q.1.eval (A.envAt k g st.data)).toNat < q.2) :
    Atc k m0 { A with regs := rs, words := ws, bounds := bs } g st where
  pc := h.pc
  fixed := h.fixed
  wf := h.wf
  m := Cut2.match_of (c := { A with regs := rs, words := ws, bounds := bs })
    (fun p hp => (hr p hp).elim (fun he => h.m.regs _ _ he) id)
    (fun w hw' => (hw w hw').elim (fun he => h.m.known w he) id)
    (fun p hp => h.m.labels p.1 p.2 (by
      have : p ∈ A.labels := hp
      show A.labels.lookup p.1 = some p.2
      rw [hs.labels] at this ⊢
      exact labS_lookup p this))
    (fun p hp => by
      have : p ∈ A.aliases := hp
      rw [hs.aliases] at this
      cases this)
    (fun p hp => by
      have : p ∈ A.vregs := hp
      rw [hs.vregs] at this
      cases this)
    (fun q hq => (hb q hq).elim (fun he => h.m.bounds _ _ he) id)
  kept := h.kept
  frame := h.frame
  outer := h.outer
  born := h.born
  p := trivial

/-- **The same state with more known words.** -/
theorem Atc.addWords (h : Atc k m0 A g st) (ws : List Write)
    (hw : ∀ w ∈ ws, ∀ i < w.n, st.data.dmem.get? ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (byteOf (w.v.eval (A.envAt k g st.data)) i)) : Atc k m0 { A with words := ws ++ A.words } g st where
  pc := h.pc
  fixed := h.fixed
  wf := h.wf
  m :=
    { regs := h.m.regs
      flags := h.m.flags
      regions := h.m.regions
      mem := h.m.mem
      labels := h.m.labels
      bounds := h.m.bounds
      aliases := h.m.aliases
      outside := h.m.outside
      known := fun w hw' => (List.mem_append.mp hw').elim (hw w) (h.m.known w)
      roRegions := h.m.roRegions
      vregs := h.m.vregs
      df := h.m.df }
  kept := h.kept
  frame := h.frame
  outer := h.outer
  born := h.born
  p := trivial

/-! ## Regions in live blocks -/

/-- `n` bytes from `a` are data memory in live blocks. -/
structure Good (σ : RtState) (d : DataMem) (a : BitVec 64) (n : Nat) : Prop where
  mapped : Mapped d a n
  noWrap : NoWrap a n
  pos : 0 < n
  block : ∀ q, InRange a n q → ∃ b ∈ σ.live, InRange b.1 b.2 q

omit [Host] in
/-- **A part of a live block.** -/
theorem good_part [Kraken.Labels] {d : DataMem} (h : RtAt rt σ d) {b : BitVec 64 × Nat} (hb : b ∈ σ.live)
    {a : BitVec 64} {o n : Nat} (ha : a = b.1 + BitVec.ofNat 64 o) (ho : o + n ≤ b.2) (hn : 0 < n) :
    Good σ d a n ∧ a.toNat = b.1.toNat + o ∧ ∀ q, InRange a n q → InRange b.1 b.2 q := by
  obtain ⟨h1, -, -, -, h2, h3⟩ := h.2.1.2.2 b hb
  have ht : a.toNat = b.1.toNat + o := by rw [ha]; exact toNat_add_ofNat _ _ (by omega)
  have hin : ∀ q, InRange a n q → InRange b.1 b.2 q := fun q hq => by
    obtain ⟨i, hi, rfl⟩ := exists_off (b := (a, n)) hq
    dsimp only
    rw [ha, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_lt (by omega)
  refine ⟨⟨fun i hi => ?_, by unfold NoWrap; omega, hn, fun q hq => ⟨b, hb, hin q hq⟩⟩, ht, hin⟩
  rw [ha, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h1 _ (by omega)

/-- A byte of a static region is none of a live block. -/
theorem static_off (h0 : StartOk rt S σ0 m0) (hS : 8 ≤ S) (hA : Atc k m0 A g st) {rs : List (Nat × Nat)}
    (hs : Shape A rs) {d : MachineData} (h : Run rt S σ0 m0 old new txt σ d) {r : Nat} {b : BitVec 64} {n : Nat}
    (hr8 : r < 8) (hb : (A.regions g)[r]? = some (b, n)) {q : BitVec 64} (hq : InRange b n q) :
    ∀ x ∈ σ.live, ¬InRange x.1 x.2 q := by
  have h1 := h0.low
  have h2 := h0.top
  refine (h.far (?_ : Far σ0 m0 q)).2.2
  rcases static_at hA hs.rs hs.labels hr8 hb with ⟨rfl, rfl⟩ | ⟨x, hx, rfl, rfl⟩
  · have hbn := Fragment.fragBase_toNat (m := m0) (by omega)
    rw [NativeRustcX64.Sym.inRange_iff (by omega)] at hq
    exact (h0.stk _ (by unfold Frm; omega)).1
  · exact ((h0.lab x hx).2 q hq).1

/-- A static region is not empty. -/
theorem static_pos (hA : Atc k m0 A g st) {rs : List (Nat × Nat)} (hs : Shape A rs) {r : Nat} {b : BitVec 64} {n : Nat}
    (hr8 : r < 8) (hb : (A.regions g)[r]? = some (b, n)) : 0 < n := by
  rcases static_at hA hs.rs hs.labels hr8 hb with ⟨-, rfl⟩ | ⟨x, hx, -, rfl⟩
  · decide
  · exact (by decide +kernel : ∀ x ∈ labT, 0 < x.2) x hx

omit [Host] in
theorem regions_low (hA : A.rs = rsS ++ rsA') (hB : B.rs = rsS ++ rsB') {g' : Nat → BitVec 64}
    (hg : ∀ j < 30, g' j = g j) {r : Nat} (hr : r < 8) : (B.regions g')[r]? = (A.regions g)[r]? := by
  rw [Cut.regions_get, Cut.regions_get, hA, hB]
  match r, hr with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp [rsS, hg]

/-- **New regions**, each in live blocks, pairwise apart. -/
theorem new_regions (h0 : StartOk rt S σ0 m0) (hS : 8 ≤ S) (hA : Atc k m0 A g st) {rs rs' : List (Nat × Nat)}
    (hs : Shape A rs) (hs' : Shape B rs') (h : Run rt S σ0 m0 old new txt σ st'.data) {g' : Nat → BitVec 64}
    (hg : ∀ j < 30, g' j = g j) (hp : ∀ x ∈ rs', Good σ st'.data.dmem (g' x.1) x.2)
    (hd : ∀ (i j : Nat) (x y : Nat × Nat), i ≠ j → rs'[i]? = some x → rs'[j]? = some y →
      Apart (g' x.1) x.2 (g' y.1) y.2) :
    ∀ r, 8 ≤ r → ∀ b n, (B.regions g')[r]? = some (b, n) → Mapped st'.data.dmem b n ∧ NoWrap b n ∧
      ∀ r2 b2 n2, r2 ≠ r → (B.regions g')[r2]? = some (b2, n2) → Apart b n b2 n2 := by
  have get : ∀ r, 8 ≤ r → ∀ b n, (B.regions g')[r]? = some (b, n) →
      ∃ x, rs'[r - 8]? = some x ∧ b = g' x.1 ∧ n = x.2 := fun r hr b n hb => by
    rw [Cut.regions_get, hs'.rs, List.getElem?_append_right (by simpa [rsS] using hr)] at hb
    obtain ⟨x, hx, he⟩ := Option.map_eq_some_iff.mp hb
    cases he
    exact ⟨x, by simpa [rsS] using hx, rfl, rfl⟩
  intro r hr b n hb
  obtain ⟨x, hx, rfl, rfl⟩ := get r hr b n hb
  have hx' := hp x (List.mem_of_getElem? hx)
  refine ⟨hx'.mapped, hx'.noWrap, fun r2 b2 n2 hne hb2 => ?_⟩
  rcases Nat.lt_or_ge r2 8 with h8 | h8
  · rw [regions_low hs.rs hs'.rs hg h8] at hb2
    have hnw : NoWrap b2 n2 := hA.wf.noWrap r2 b2 n2 hb2
    refine apart_of_off hx'.noWrap hnw hx'.pos (static_pos hA hs h8 hb2) fun q hq hq2 => ?_
    obtain ⟨y, hy, hin⟩ := hx'.block q hq
    exact static_off h0 hS hA hs h h8 hb2 hq2 y hy hin
  · obtain ⟨y, hy, rfl, rfl⟩ := get r2 h8 b2 n2 hb2
    exact hd _ _ x y (by omega) hx hy

/-- The ghosts below `N`, when an edge gives none of them. -/
theorem gOf_low {N : Nat} {σs : List (Nat × Sym)} (hσ : σs.all (fun q => decide (N ≤ q.1)) = true)
    {d : MachineData} : ∀ j < N, gOf σs (A.envAt k g d) j = g j := fun j hj => by
  have hl : σs.lookup j = none := by
    rw [List.lookup_eq_none_iff]
    intro p hp
    have := List.all_eq_true.mp hσ p hp
    simp only [decide_eq_true_eq] at this
    simp only [bne_iff_ne, ne_eq]
    omega
  unfold gOf sv
  rw [hl]
  rfl

/-- **A walk's leaf at a cut** `B`, all of whose regions past the static ones are new. -/
theorem Atc.jump (h0 : StartOk rt S σ0 m0) (hS : 8 ≤ S) (hA : Atc k m0 A g st) {rs rs' : List (Nat × Nat)}
    (hs : Shape A rs) (hs' : Shape B rs') (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) (h : Run rt S σ0 m0 old new txt σ st'.data) {σs : List (Nat × Sym)}
    {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σs A B 8 Sy lim = true)
    (hσ : σs.all (fun q => decide (30 ≤ q.1)) = true)
    (hp : ∀ x ∈ rs', Good σ st'.data.dmem (gOf σs (A.envAt k g st.data) x.1) x.2)
    (hd : ∀ (i j : Nat) (x y : Nat × Nat), i ≠ j → rs'[i]? = some x → rs'[j]? = some y →
      Apart (gOf σs (A.envAt k g st.data) x.1) x.2 (gOf σs (A.envAt k g st.data) y.1) y.2)
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gOf σs (A.envAt k g st.data)) st'.data)).toNat < q.2) :
    Atc k m0 B (gOf σs (A.envAt k g st.data)) st' :=
  edge hA hm hpc hok hs'.born (new_regions h0 hS hA hs hs' h (gOf_low hσ) hp hd) hs'.aliases hbd trivial

/-- **A walk's leaf at a cut with the static regions alone.** -/
theorem Atc.jump0 (h0 : StartOk rt S σ0 m0) (hS : 8 ≤ S) (hA : Atc k m0 A g st) {rs : List (Nat × Nat)}
    (hs : Shape A rs) (hs' : Shape B []) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) (h : Run rt S σ0 m0 old new txt σ st'.data) {σs : List (Nat × Sym)}
    {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σs A B 8 Sy lim = true)
    (hσ : σs.all (fun q => decide (30 ≤ q.1)) = true) (hbd : B.bounds = []) :
    Atc k m0 B (gOf σs (A.envAt k g st.data)) st' :=
  hA.jump h0 hS hs hs' hm hpc h hok hσ (fun _ hx => absurd hx List.not_mem_nil)
    (fun _ _ _ _ _ hx => (by cases hx)) (fun _ hq => (by rw [hbd] at hq; cases hq))

end

end

end ProverAsm.Layout.X64.Wiring
