module

public import ProverX64V3Clmul.Runtime.RealRun.State

/-!
# Two recorded memories, page by page

The stops of a record share one file of pages, so memory that no step wrote has the same page number at two stops. `sameRun` compares two runs of bytes: where the page numbers are the same it reads no byte.
A record of the trace `recursion` has more than a gigabyte in each stop, and most of it is the same.

- `PageSrc.same`: the same file (`memEq`: first by the pointer) and the same page number.
- `sameRun free g0 g i0 i n`, `sameRun_of`: for each `j < n` the bytes `i0 + j` of `g0` and `i + j` of `g` are the same, or `free j`.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

@[expose] public section

/-- The same file: by the pointer, or else by the bytes. -/
def memEq (m m' : ByteArray) : Bool := withPtrEq m m' (fun _ ↦ decide (m = m')) fun h ↦ decide_eq_true h

/-- The page `k` of the one and the page `k'` of the other are one page of one file. -/
def PageSrc.same (p p' : PageSrc) (k k' : Nat) : Bool := decide (u32At p.pages (p.first + k) = u32At p'.pages (p'.first + k')) && memEq p.mem p'.mem

/-- The page of the byte `i0` of `g0`, `k` pages on, is that of the byte `i` of `g`, and the two bytes have one place in it. -/
def samePage (g0 g : Region) (i0 i k : Nat) : Bool :=
  match g0.src, g.src with
  | some p0, some p => decide (i0 % 4096 = i % 4096) && decide (p0.start % 4096 = p.start % 4096) && p0.same p (i0 / 4096 + k) (i / 4096 + k)
  | _, _ => false

/-- For each `j < n` the bytes `i0 + j` of `g0` and `i + j` of `g` are the same, or `free j`. -/
def sameRun (free : Nat → Bool) (g0 g : Region) (i0 i n : Nat) : Bool :=
  allBelow (fun k ↦ samePage g0 g i0 i k ||
    allBelow (fun r ↦ let t := 4096 * k + r; decide (t < i0 % 4096) || decide (i0 % 4096 + n ≤ t) || let j := t - i0 % 4096; g0.get (i0 + j) == g.get (i + j) || free j) 4096) ((i0 % 4096 + n + 4095) / 4096)

end

public section

theorem memEq_of {m m' : ByteArray} (h : memEq m m' = true) : m = m' := of_decide_eq_true h

theorem samePage_of {g0 g : Region} {i0 i k j : Nat} (h : samePage g0 g i0 i k = true) (hk : (i0 % 4096 + j) / 4096 = k) : g0.get (i0 + j) = g.get (i + j) := by
  unfold samePage at h
  split at h
  · rename_i p0 p h0 h1
    simp only [PageSrc.same, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h2, h3⟩, h4, h5⟩ := h
    rw [g0.src_ok p0 h0, g.src_ok p h1, PageSrc.get, PageSrc.get, memEq_of h5]
    have e0 : p0.first + (i0 + j) / 4096 = p0.first + (i0 / 4096 + k) := by omega
    have e : p.first + (i + j) / 4096 = p.first + (i / 4096 + k) := by omega
    have e' : (p0.start + (i0 + j)) % 4096 = (p.start + (i + j)) % 4096 := by omega
    rw [e0, e, e', h4]
  · cases h

theorem sameRun_of {free : Nat → Bool} {g0 g : Region} {i0 i n : Nat} (h : sameRun free g0 g i0 i n = true) {j : Nat} (hj : j < n) : g0.get (i0 + j) = g.get (i + j) ∨ free j = true := by
  have h := allBelow_iff.mp h ((i0 % 4096 + j) / 4096) (by omega)
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact .inl (samePage_of h rfl)
  · have h := allBelow_iff.mp h ((i0 % 4096 + j) % 4096) (Nat.mod_lt _ (by decide))
    have e : 4096 * ((i0 % 4096 + j) / 4096) + (i0 % 4096 + j) % 4096 = i0 % 4096 + j := Nat.div_add_mod _ _
    simp only [e, Nat.add_sub_cancel_left, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with (h | h) | h
    · omega
    · omega
    · exact h

end

end ProverX64V3Clmul.Runtime.RealRun
