module

public import ProverAsm.Runtime.X64.Topology.Stops
public import ProverAsm.Runtime.X64.Topology.PathBack.Frame

/-!
# The contracts of `std::path`'s functions that read a path from its end

`Components` is 59 bytes: the rest of the path (address at `0`, length at `8`), its prefix (tag at `16`), the state of
its front (`56`) and of its back (`57`), and whether the path has a root (`58`). The states are `0` prefix,
`1` start, `2` body, `3` done.

For the other directories, as an `Eff`:

- `AsPathSpec`: `Components::as_path` gives a part of the path's bytes;
- `PopSpec`: `PathBuf::pop` shortens the path. What its callers' loops need: the new length is at most the old one;
  if it is the old one, every byte is `/` or `.` (`PathOrd`); and popping a file name of three bytes or more gives at
  most what was before it, if that is not empty.

Inside this directory, as a `MemEff`: `ParseSpec`, `NextBackSpec`, `AsPathMem`. Each cut of a path is next to a byte of
ASCII (`Edge`).
-/

namespace ProverAsm.Runtime.Topo.PathBack

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk

@[expose] public section

/-- `Components::parse_next_component_back`. -/
def parseLabel : Label :=
  "_RNvMs8_NtCs8ZKwes1zzDd_3std4pathNtB5_10Components25parse_next_component_back"

/-- `<Components as DoubleEndedIterator>::next_back`. -/
def nextBackLabel : Label :=
  "_RNvXsj_NtCs8ZKwes1zzDd_3std4pathNtB5_10ComponentsNtNtNtNtCskADBYZwJmSU_4core4iter6traits12double_ended19DoubleEndedIterator9next_back"

/-- `Components::as_path`. -/
def asPathLabel : Label :=
  "_RNvMs8_NtCs8ZKwes1zzDd_3std4pathNtB5_10Components7as_path"

/-- `PathBuf::pop`. -/
def popLabel : Label :=
  "_RNvMsr_NtCs8ZKwes1zzDd_3std4pathNtB5_7PathBuf3pop"

/-- **A path of more than separators and dots**: some of the `n` bytes at `p` is neither `/` nor `.`. -/
def PathOrd (d : DataMem) (p : BitVec 64) (n : Nat) : Prop :=
  ∃ i < n, bt d (p + BitVec.ofNat 64 i) ≠ 47 ∧ bt d (p + BitVec.ofNat 64 i) ≠ 46

/-! ## For the other directories -/

/-- **`Components::as_path(self)`** (RDI): the path that is left, `n` bytes at `p`. The result (RAX, RDX) is a part of
it. The root byte is a `bool`: with another value the loop over a last component `.` never ends. -/
def AsPathSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ p n, TopoOrStop (Kraken.label! asPathLabel)
    (fun m ↦ CallOk rt S σ [] m ∧ CallerBytes σ S m (reg m .rdi) 59 ∧ WordAt m.dmem (reg m .rdi) 8 p.toNat ∧
      WordAt m.dmem (reg m .rdi + 8#64) 8 n ∧ CallerBytes σ S m p n ∧
      ∃ r ≤ 1, WordAt m.dmem (reg m .rdi + 58#64) 1 r)
    (fun m m' ↦ Eff rt S σ σ NoG [] [] m m' ∧ ∃ i j, i ≤ j ∧ j ≤ n ∧ reg m' .rax = p + BitVec.ofNat 64 i ∧
      (reg m' .rdx).toNat = j - i)

/-! ## Inside the directory -/

/-- **The fields of `Components` that its back reads**: the path, `n` bytes at `p`, the front's state `F` and the root
byte `R`. -/
structure CompsAt (d : DataMem) (c p : BitVec 64) (n F R : Nat) : Prop where
  ptr : WordAt d c 8 p.toNat
  len : WordAt d (c + 8#64) 8 n
  front : WordAt d (c + 56#64) 1 F
  root : WordAt d (c + 58#64) 1 R

/-- `Components::len_before_body`: the bytes of the root, or of a first `.`, while the front is not past them. `b` is
the path's bytes. -/
def lbe (F R n : Nat) (b : Nat → Nat) : Nat :=
  if F < 2 then (if R = 0 then (if 0 < n ∧ b 0 = 46 ∧ (n = 1 ∨ b 1 = 47) then 1 else 0) else 1) else 0

/-- The bytes of a path. -/
abbrev bts (d : DataMem) (p : BitVec 64) (i : Nat) : Nat := bt d (p + BitVec.ofNat 64 i)

/-- The tag of `Option<Component>` for a component of `k` bytes that starts with `x`, `y`: `255` none (empty or `.`),
`8` `..`, `9` a name. -/
def tagOf (k x y : Nat) : Nat :=
  if k = 0 ∨ (k = 1 ∧ x = 46) then 255 else if k = 2 ∧ x = 46 ∧ y = 46 then 8 else 9

/-- **The last component** starts at `c`, after the `l` bytes that do not count; `z` is its length and that of the
separator before it, `t` its tag. -/
structure LastComp (n l : Nat) (b : Nat → Nat) (c z t : Nat) : Prop where
  lc : l ≤ c
  cn : c ≤ n
  sep : (c = l ∧ z = n - c) ∨ (l < c ∧ b (c - 1) = 47 ∧ z = n - c + 1)
  nos : ∀ i, c ≤ i → i < n → b i ≠ 47
  tag : t = tagOf (n - c) (b c) (b (c + 1))

theorem tagOf_eq {k x y : Nat} (h : tagOf k x y = 255) : k = 0 ∨ (k = 1 ∧ x = 46) := by
  unfold tagOf at h
  split at h
  · assumption
  · split at h <;> omega

/-- The size of the last component stays in what counts. -/
theorem LastComp.size {n l : Nat} {b : Nat → Nat} {c z t : Nat} (h : LastComp n l b c z t) : z ≤ n - l := by
  have h1 := h.lc
  have h2 := h.cn
  rcases h.sep with ⟨h3, h4⟩ | ⟨h3, -, h4⟩ <;> omega

/-- **A component that is none is dropped with at least a byte**, so the loops over them end. -/
theorem LastComp.pos {n l : Nat} {b : Nat → Nat} {c z : Nat} (h : LastComp n l b c z 255) (hl : l < n) : 0 < z := by
  have h1 := h.cn
  have h2 := tagOf_eq h.tag.symm
  rcases h.sep with ⟨h3, h4⟩ | ⟨h3, -, h4⟩ <;> omega

theorem LastComp.tags {n l : Nat} {b : Nat → Nat} {c z t : Nat} (h : LastComp n l b c z t) :
    t = 255 ∨ t = 8 ∨ t = 9 := by
  rw [h.tag]
  unfold tagOf
  split
  · exact .inl rfl
  · split
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)

/-- What does not count depends on the path's bytes only. -/
theorem lbe_congr {F R n : Nat} {b b' : Nat → Nat} (h : ∀ i < n, b i = b' i) : lbe F R n b = lbe F R n b' := by
  unfold lbe
  by_cases h0 : n = 0
  · subst h0
    rfl
  · rw [h 0 (by omega)]
    by_cases h1 : n = 1
    · subst h1
      simp
    · rw [h 1 (by omega)]

/-- What does not count, in a path without a root before the front. -/
theorem lbe_dot {F n : Nat} (hF : F < 2) (b : Nat → Nat) :
    lbe F 0 n b = if 0 < n ∧ b 0 = 46 ∧ (n = 1 ∨ b 1 = 47) then 1 else 0 := by
  unfold lbe
  rw [ite_eq_left hF, ite_eq_left rfl]

/-- The last component depends on the path's bytes only. -/
theorem LastComp.congr {n l : Nat} {b b' : Nat → Nat} {c z t : Nat} (h : LastComp n l b c z t)
    (hb : ∀ i < n, b i = b' i) : LastComp n l b' c z t := by
  have h1 := h.cn
  refine ⟨h.lc, h1, ?_, fun i h2 h3 ↦ by rw [← hb i h3]; exact h.nos i h2 h3, ?_⟩
  · exact h.sep.imp id fun ⟨h2, h3, h4⟩ ↦ ⟨h2, by rw [← hb (c - 1) (by omega)]; exact h3, h4⟩
  · refine h.tag.trans ?_
    by_cases h2 : n - c = 0
    · rw [h2]
      rfl
    · rw [hb c (by omega)]
      by_cases h3 : n - c = 1
      · rw [h3]
        simp [tagOf]
      · rw [hb (c + 1) (by omega)]

/-- **A cut at `x` next to a byte of ASCII**, so not in a character. -/
def Edge (b : Nat → Nat) (x : Nat) : Prop := x = 0 ∨ b (x - 1) < 128 ∨ b x < 128

theorem Edge.congr {b b' : Nat → Nat} {n x : Nat} (h : Edge b x) (hx : x < n) (hb : ∀ i < n, b i = b' i) : Edge b' x := by
  unfold Edge at h ⊢
  rwa [← hb (x - 1) (by omega), ← hb x hx]

theorem lbe_le (F R n : Nat) (b : Nat → Nat) : lbe F R n b ≤ 1 := by
  unfold lbe
  split
  · split
    · split <;> decide
    · exact Nat.le_refl 1
  · exact Nat.zero_le 1

/-- What does not count is a byte of ASCII: the root's `/` or a first `.`. -/
theorem lbe_ascii {F R n : Nat} {b : Nat → Nat} (hR : R ≤ 1) (hs : R = 1 → b 0 = 47) (h : lbe F R n b = 1) : b 0 < 128 := by
  unfold lbe at h
  split at h
  · split at h
    · split at h
      · rename_i h1
        have := h1.2.1
        omega
      · omega
    · have := hs (by omega)
      omega
  · omega

/-- **The last component is cut off next to its separator**, or after what does not count. -/
theorem LastComp.edge {n l : Nat} {b : Nat → Nat} {c z t : Nat} (h : LastComp n l b c z t) (hl : l ≤ 1) (h0 : l = 1 → b 0 < 128) :
    Edge b (n - z) := by
  have h1 := h.cn
  rcases h.sep with ⟨h2, h3⟩ | ⟨h2, h3, h4⟩
  · rw [show n - z = l by omega]
    rcases (by omega : l = 0 ∨ l = 1) with h4 | h4
    · exact .inl h4
    · rw [h4]
      exact .inr (.inl (h0 h4))
  · rw [show n - z = c - 1 by omega]
    exact .inr (.inr (by rw [h3]; decide))

/-- The entry of `parse_next_component_back(out, self)` (RDI, RSI). -/
structure ParsePre (S : Nat) (p : BitVec 64) (n F R : Nat) (m : MachineData) : Prop where
  stk : StackOk m S
  df : m.df = false
  out : Off S m (reg m .rdi) 32
  self : Off S m (reg m .rsi) 59
  path : Off S m p n
  sep : Apart (reg m .rdi) 32 (reg m .rsi) 59
  sepPath : Apart (reg m .rdi) 32 p n
  comps : CompsAt m.dmem (reg m .rsi) p n F R
  root : R ≤ 1
  body : lbe F R n (bts m.dmem p) < n

/-- **`parse_next_component_back(out, self)`**, for a path longer than what does not count, so that its two slice
checks hold: `out` is the length to drop and the component. -/
def ParseSpec [Host] (S : Nat) : Prop :=
  ∀ p n F R, Spec (Kraken.label! parseLabel) (ParsePre S p n F R)
    (fun m m' ↦ MemEff S (InRange (reg m .rdi) 32) m m' ∧
      ∃ c z t, LastComp n (lbe F R n (bts m.dmem p)) (bts m.dmem p) c z t ∧ WordAt m'.dmem (reg m .rdi) 8 z ∧
        WordAt m'.dmem (reg m .rdi + 8#64) 1 t)

/-- The entry of `as_path(self)` (RDI). -/
structure AsPathPre (S : Nat) (p : BitVec 64) (n F R : Nat) (m : MachineData) : Prop where
  stk : StackOk m S
  df : m.df = false
  self : Off S m (reg m .rdi) 59
  path : Off S m p n
  comps : CompsAt m.dmem (reg m .rdi) p n F R
  root : R ≤ 1

/-- **`as_path(self)`.** With the front at the start it drops only the path's end, and its cut is next to a byte of ASCII. -/
def AsPathMem [Host] (S : Nat) : Prop :=
  ∀ p n F R, Spec (Kraken.label! asPathLabel) (AsPathPre S p n F R)
    (fun m m' ↦ MemEff S NoG m m' ∧ ∃ i j, i ≤ j ∧ j ≤ n ∧ reg m' .rax = p + BitVec.ofNat 64 i ∧
      (reg m' .rdx).toNat = j - i ∧
      (F = 1 → i = 0 ∧ ((R = 1 → bts m.dmem p 0 = 47) → j < n → Edge (bts m.dmem p) j)))

/-- The bytes `next_back(out, self)` (RDI, RSI) writes. -/
def NextG (m : MachineData) (q : BitVec 64) : Prop := InRange (reg m .rdi) 56 q ∨ InRange (reg m .rsi) 59 q

/-- The entry of `next_back(out, self)`, for the `Components` of a whole path: its front at the start, its back in the
body, its root byte whether it starts with `/`. -/
structure NextPre (S : Nat) (p : BitVec 64) (n R : Nat) (m : MachineData) : Prop where
  stk : StackOk m S
  df : m.df = false
  out : Off S m (reg m .rdi) 56
  self : Off S m (reg m .rsi) 59
  path : Off S m p n
  sep : Apart (reg m .rdi) 56 (reg m .rsi) 59
  sepOut : 0 < n → Apart (reg m .rdi) 56 p n
  sepSelf : 0 < n → Apart (reg m .rsi) 59 p n
  comps : CompsAt m.dmem (reg m .rsi) p n 1 R
  back : WordAt m.dmem (reg m .rsi + 57#64) 1 2
  root : R ≤ 1
  slash : R = 1 → 0 < n ∧ bts m.dmem p 0 = 47

/-- **What `next_back` leaves**: the path cut to `n'` bytes, its tag `t` (`6` the root, `7` a first `.`, `255` none).
No component but the root: the path has only separators and dots. A component: the path is shorter. A last name of
three bytes or more after a separator at `s > 0`: the path is cut there. Three bytes or more with no separator but
perhaps the first: a byte or none stays. The cut is next to a byte of ASCII. -/
structure NextPost (n : Nat) (b : Nat → Nat) (n' t : Nat) : Prop where
  le : n' ≤ n
  none : t = 255 ∨ t = 6 → ∀ i < n, b i = 47 ∨ b i = 46
  some : t = 255 ∨ t = 6 ∨ (6 < t ∧ t < 10 ∧ n' < n)
  name : ∀ s, 0 < s → s + 4 ≤ n → b s = 47 → (∀ i, s < i → i < n → b i ≠ 47) → t = 9 ∧ n' = s
  one : 3 ≤ n → (∀ i, 1 ≤ i → i < n → b i ≠ 47) → n' ≤ 1 ∧ (t = 8 ∨ t = 9)
  edge : n' < n → Edge b n'

theorem NextPost.congr {n : Nat} {b b' : Nat → Nat} {n' t : Nat} (h : NextPost n b n' t) (hb : ∀ i < n, b i = b' i) :
    NextPost n b' n' t := by
  refine ⟨h.le, fun h1 i hi ↦ by rw [← hb i hi]; exact h.none h1 i hi, h.some, fun s h1 h2 h3 h4 ↦ ?_,
    fun h1 h2 ↦ h.one h1 fun i h3 h4 ↦ by rw [hb i h4]; exact h2 i h3 h4, fun h1 ↦ (h.edge h1).congr h1 hb⟩
  exact h.name s h1 h2 (by rw [hb s (by omega)]; exact h3) fun i h5 h6 ↦ by rw [hb i h6]; exact h4 i h5 h6

/-- **`next_back(out, self)`.** -/
def NextBackSpec [Host] (S : Nat) : Prop :=
  ∀ p n R, Spec (Kraken.label! nextBackLabel) (NextPre S p n R)
    (fun m m' ↦ MemEff S (NextG m) m m' ∧ ∃ n' t, NextPost n (bts m.dmem p) n' t ∧
      CompsAt m'.dmem (reg m .rsi) p n' 1 R ∧ WordAt m'.dmem (reg m .rdi) 1 t)

end

end ProverAsm.Runtime.Topo.PathBack
