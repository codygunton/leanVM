module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.Cb
public import ProverX64V3Clmul.KeccakGkr.WitLayer.Spec
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessLayer

/-!
# C9.05

`Deployment.C9.Target.layer_spec`: `Witness::layer`, placed anywhere, meets `Skip.LayerSpec`, with its stops named, for every witness `V`, stack `S ≥ 16` and `bound`. The row checks the precondition inside the conclusion at the first arrival at
the function's entry.

The variables:

- `k : ℕ`: where the function is placed (the host's); the row prints it.
- `S : ℕ`: chosen, 16.
- `w : BitVec 64`: `rdi`.
- `V : WitV`: read from the memory at `w` (`witOf`): the extents' headers at `w + 8` (their count at `w + 16`), the padding at `w + 24` (none when its capacity word is `-1`), `written` at `w + 80`; each extent's data
  is its words in memory.
- `bound : ℕ`: free, chosen `rdx + 1` (the theorem lets it exceed `V.written`: a padded block has `g ≥ written`). Only `pre.lt` names `bound`: `Skip.LayerPre` has `rdx < bound` and its conclusion does not use it.

What the theorem claims: the contract alone.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.KeccakGkr.WitLayer

@[expose] public section

/-- The extent whose header is at `h`: the buffer at `h + 8`, the length, `first` and `count`, its words in memory. -/
def extAt (s : Stop) (h : BitVec 64) : Ext where
  ptr := BitVec.ofNat 64 (wordVal s (h + BitVec.ofNat 64 8) 8)
  len := wordVal s (h + BitVec.ofNat 64 16) 8
  first := wordVal s (h + BitVec.ofNat 64 24) 8
  count := wordVal s (h + BitVec.ofNat 64 32) 8
  dat := fun j ↦ BitVec.ofNat 64 (wordVal s (BitVec.ofNat 64 (wordVal s (h + BitVec.ofNat 64 8) 8) + BitVec.ofNat 64 (8 * j)) 8)

/-- The padding: none when its capacity word is `-1`. -/
def padOfN (nc : BitVec 64) (s : Stop) (w : BitVec 64) : Option Ext :=
  if wordVal s (w + BitVec.ofNat 64 24) 8 = nc.toNat then none else some (extAt s (w + BitVec.ofNat 64 24))

/-- The padding of the witness: `padOfN` with `noneCap`. -/
def padOf (s : Stop) (w : BitVec 64) : Option Ext := padOfN noneCap s w

/-- **The witness at `w`**, read from the memory. -/
def witOf (s : Stop) (w : BitVec 64) : WitV where
  extsPtr := BitVec.ofNat 64 (wordVal s (w + BitVec.ofNat 64 8) 8)
  exts := (List.range (wordVal s (w + BitVec.ofNat 64 16) 8)).map fun i ↦
    extAt s (BitVec.ofNat 64 (wordVal s (w + BitVec.ofNat 64 8) 8) + BitVec.ofNat 64 (40 * i))
  pad := padOfN noneCap s w
  written := wordVal s (w + BitVec.ofNat 64 80) 8

/-- `ExtHdr` at the stop. -/
def extHdrB (s : Stop) (h : BitVec 64) (e : Ext) : Bool :=
  wordAtG s (h + BitVec.ofNat 64 8) e.ptr && wordAtG s (h + BitVec.ofNat 64 16) (BitVec.ofNat 64 e.len) &&
    wordAtG s (h + BitVec.ofNat 64 24) (BitVec.ofNat 64 e.first) && wordAtG s (h + BitVec.ofNat 64 32) (BitVec.ofNat 64 e.count)

/-- `ExtOk` at the stop. -/
def extOkB (s : Stop) (e : Ext) : Bool :=
  decide (e.first + e.count < 2 ^ 64) && decide (e.len < 2 ^ 61) && noWrapB e.ptr (8 * e.len) &&
    allBelow (fun j ↦ wordAtB s (e.ptr + BitVec.ofNat 64 (8 * j)) 8 (e.dat j).toNat) e.len

/-- The padding's part of `WitAt`. -/
def padAtBN (nc : BitVec 64) (s : Stop) (w : BitVec 64) : Bool :=
  if wordVal s (w + BitVec.ofNat 64 24) 8 = nc.toNat then wordAtG s (w + BitVec.ofNat 64 24) nc
  else decide (BitVec.ofNat 64 (wordVal s (w + BitVec.ofNat 64 24) 8) ≠ nc) &&
      wordAtG s (w + BitVec.ofNat 64 24) (BitVec.ofNat 64 (wordVal s (w + BitVec.ofNat 64 24) 8)) &&
      extHdrB s (w + BitVec.ofNat 64 24) (extAt s (w + BitVec.ofNat 64 24)) && extOkB s (extAt s (w + BitVec.ofNat 64 24))

/-- The padding's part of `WitAt`. -/
def padAtB (s : Stop) (w : BitVec 64) : Bool := padAtBN noneCap s w

/-- `WitAt w (witOf s w)` at the stop. -/
def witAtBV (s : Stop) (w : BitVec 64) (V : WitV) : Bool :=
  mappedAtB s w 88 && noWrapB w 88 && wordAtG s (w + BitVec.ofNat 64 8) V.extsPtr &&
    wordAtG s (w + BitVec.ofNat 64 16) (BitVec.ofNat 64 V.exts.length) &&
    wordAtG s (w + BitVec.ofNat 64 80) (BitVec.ofNat 64 V.written) && decide (V.written < 2 ^ 64) &&
    decide (40 * V.exts.length < 2 ^ 64) && noWrapB V.extsPtr (40 * V.exts.length) &&
    mappedAtB s V.extsPtr (40 * V.exts.length) &&
    allBelow (fun i ↦ extHdrB s (V.extsPtr + BitVec.ofNat 64 (40 * i)) (extAt s (V.extsPtr + BitVec.ofNat 64 (40 * i))) &&
      extOkB s (extAt s (V.extsPtr + BitVec.ofNat 64 (40 * i)))) V.exts.length &&
    padAtBN noneCap s w

/-- `WitAt w (witOf s w)` at the stop. -/
def witAtB (s : Stop) (w : BitVec 64) : Bool := witAtBV s w (witOf s w)

/-- The witness's bytes as regions: `WitFp`. -/
def witRegions (w : BitVec 64) (V : WitV) : List (BitVec 64 × Nat) :=
  [(w, 88), (V.extsPtr, 40 * V.exts.length)] ++ (V.exts ++ V.pad.toList).map fun e ↦ (e.ptr, 8 * e.len)

/-- The `S` bytes below `rsp` and the return address are apart from the witness's bytes. -/
def witApartStackBV (s : Stop) (S : Nat) (w : BitVec 64) (V : WitV) : Bool := offStackB s S (witRegions w V)

/-- The same, for `witOf`. -/
def witApartStackB (s : Stop) (S : Nat) (w : BitVec 64) : Bool := witApartStackBV s S w (witOf s w)

end

public section

theorem extHdr_of {s : Stop} {h : BitVec 64} {e : Ext} (hh : extHdrB s h e = true) : ExtHdr s.data.dmem h e := by
  simp only [extHdrB, Bool.and_eq_true] at hh
  exact ⟨wordAtG_of hh.1.1.1, wordAtG_of hh.1.1.2, wordAtG_of hh.1.2, wordAtG_of hh.2⟩

theorem extOk_of {s : Stop} {e : Ext} (hh : extOkB s e = true) : ExtOk s.data.dmem e := by
  simp only [extOkB, Bool.and_eq_true, decide_eq_true_eq] at hh
  exact ⟨hh.1.1.1, hh.1.1.2, noWrap_of hh.1.2, fun j hj ↦ wordAt_of (allBelow_iff.mp hh.2 j hj)⟩

theorem padAt_aux (nc : BitVec 64) {s : Stop} {w : BitVec 64} (h : padAtBN nc s w = true) :
    match padOfN nc s w with
    | none => KeccakF.WordAt s.data.dmem (w + BitVec.ofNat 64 24) nc
    | some e => (∃ c, c ≠ nc ∧ KeccakF.WordAt s.data.dmem (w + BitVec.ofNat 64 24) c) ∧
        ExtHdr s.data.dmem (w + BitVec.ofNat 64 24) e ∧ ExtOk s.data.dmem e := by
  by_cases hc : wordVal s (w + BitVec.ofNat 64 24) 8 = nc.toNat
  · have e : padOfN nc s w = none := by simp [padOfN, hc]
    rw [e]
    simp only [padAtBN, hc, ite_true] at h
    exact wordAtG_of h
  · have e : padOfN nc s w = some (extAt s (w + BitVec.ofNat 64 24)) := by simp [padOfN, hc]
    rw [e]
    simp only [padAtBN, hc, ite_false] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨⟨_, h.1.1.1, wordAtG_of h.1.1.2⟩, extHdr_of h.1.2, extOk_of h.2⟩

theorem extsAt_aux {s : Stop} {V : WitV}
    (hexts : ∀ i (hi : i < V.exts.length), V.exts[i] = extAt s (V.extsPtr + BitVec.ofNat 64 (40 * i)))
    (h : allBelow (fun i ↦ extHdrB s (V.extsPtr + BitVec.ofNat 64 (40 * i)) (extAt s (V.extsPtr + BitVec.ofNat 64 (40 * i))) &&
      extOkB s (extAt s (V.extsPtr + BitVec.ofNat 64 (40 * i)))) V.exts.length = true) :
    ∀ i (hi : i < V.exts.length), ExtHdr s.data.dmem (V.extsPtr + BitVec.ofNat 64 (40 * i)) V.exts[i] ∧ ExtOk s.data.dmem V.exts[i] := by
  intro i hi
  have := allBelow_iff.mp h i hi
  simp only [Bool.and_eq_true] at this
  have e := hexts i hi
  generalize V.exts[i] = E at e ⊢
  subst e
  exact ⟨extHdr_of this.1, extOk_of this.2⟩

theorem witAt_a {s : Stop} {w : BitVec 64} {V : WitV} (h : witAtBV s w V = true) :
    Mapped s.data.dmem w 88 ∧ NoWrap w 88 ∧ KeccakF.WordAt s.data.dmem (w + BitVec.ofNat 64 8) V.extsPtr ∧
    KeccakF.WordAt s.data.dmem (w + BitVec.ofNat 64 16) (BitVec.ofNat 64 V.exts.length) ∧
    KeccakF.WordAt s.data.dmem (w + BitVec.ofNat 64 80) (BitVec.ofNat 64 V.written) ∧ V.written < 2 ^ 64 ∧
    40 * V.exts.length < 2 ^ 64 ∧ NoWrap V.extsPtr (40 * V.exts.length) ∧ Mapped s.data.dmem V.extsPtr (40 * V.exts.length) := by
  simp only [witAtBV, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
  exact ⟨mappedAt_of h1, noWrap_of h2, wordAtG_of h3, wordAtG_of h4, wordAtG_of h5, h6, h7, noWrap_of h8, mappedAt_of h9⟩

theorem witAt_e {s : Stop} {w : BitVec 64} {V : WitV} (h : witAtBV s w V = true) :
    allBelow (fun i ↦ extHdrB s (V.extsPtr + BitVec.ofNat 64 (40 * i)) (extAt s (V.extsPtr + BitVec.ofNat 64 (40 * i))) &&
      extOkB s (extAt s (V.extsPtr + BitVec.ofNat 64 (40 * i)))) V.exts.length = true := by
  simp only [witAtBV, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

theorem witAt_p {s : Stop} {w : BitVec 64} {V : WitV} (h : witAtBV s w V = true) : padAtBN noneCap s w = true := by
  simp only [witAtBV, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

theorem witAt_aux {s : Stop} {w : BitVec 64} {V : WitV}
    (hexts : ∀ i (hi : i < V.exts.length), V.exts[i] = extAt s (V.extsPtr + BitVec.ofNat 64 (40 * i)))
    (hpad : V.pad = padOfN noneCap s w) (h : witAtBV s w V = true) : WitAt w V s.data.dmem := by
  have ha := witAt_a h
  have he := extsAt_aux hexts (witAt_e h)
  have hp : match padOfN noneCap s w with
    | none => KeccakF.WordAt s.data.dmem (w + BitVec.ofNat 64 24) noneCap
    | some e => (∃ c, c ≠ noneCap ∧ KeccakF.WordAt s.data.dmem (w + BitVec.ofNat 64 24) c) ∧
        ExtHdr s.data.dmem (w + BitVec.ofNat 64 24) e ∧ ExtOk s.data.dmem e := padAt_aux noneCap (witAt_p h)
  refine ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.1,
    ha.2.2.2.2.2.2.2.2, he, ?_⟩
  rw [hpad]
  exact hp

theorem witOf_exts (s : Stop) (w : BitVec 64) (i : Nat) (hi : i < (witOf s w).exts.length) :
    (witOf s w).exts[i] = extAt s ((witOf s w).extsPtr + BitVec.ofNat 64 (40 * i)) := by
  simp [witOf]

theorem witAt_of {s : Stop} {w : BitVec 64} (h : witAtB s w = true) : WitAt w (witOf s w) s.data.dmem :=
  witAt_aux (witOf_exts s w) rfl h

theorem witApartStack_aux {s : Stop} {S : Nat} {w : BitVec 64} {V : WitV} (h : witApartStackBV s S w V = true) :
    ∀ p, scratchRet s.data S p → ¬ WitFp w V p := by
  intro p hp hfp
  refine offStack_of h p ?_ hp
  rcases hfp with h1 | h1 | ⟨e, he, h1⟩
  · exact ⟨_, List.mem_cons_self .., h1⟩
  · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), h1⟩
  · exact ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩), h1⟩

theorem witApartStack_of {s : Stop} {S : Nat} {w : BitVec 64} (h : witApartStackB s S w = true) :
    ∀ p, scratchRet s.data S p → ¬ WitFp w (witOf s w) p := witApartStack_aux h

end

namespace Rows

@[expose] public section

/-- The symbol of `Witness::layer`. -/
def layerSym : String := "_RNvMs1_NtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul7witnessNtB5_7Witness5layer"

def rowC9_05 : Row :=
  let e := layerSym
  let S := 16
  let regs := fun (s : Stop) ↦ s!"rdi {s.reg .rdi} rdx {s.reg .rdx} rsp {s.reg .rsp}"
  { id := "C9.05"
    thm := "Deployment.C9.Target.layer_spec"
    work := ["C9.05"]
    stops := [{ id := e, sym := some e }]
    premises := [
      placedPremise "Placed" ProverX64V3Clmul.KeccakGkr.WitnessLayer.code,
      codeAt e e,
      { name := "le", stops := [], check := fun _ ↦ (.holds, "S = 16") },
      atStop e "LayerPre.StackOk" (fun s ↦ stackB s S) regs "S = 16",
      { name := "LayerPre.reg", stops := [e], check := fun c ↦ c.at e fun _ ↦ (.holds, "w = rdi") },
      atStop e "LayerPre.lt" (fun s ↦ decide ((s.reg .rdx).toNat < (s.reg .rdx).toNat + 1)) regs
        "bound = rdx + 1: the text lets bound exceed V.written (padded blocks have g ≥ written)",
      atStop e "LayerPre.WitAt" (fun s ↦ witAtB s (s.reg .rdi)) regs "V = the witness read at rdi",
      atStop e "LayerPre.forall" (fun s ↦ witApartStackB s S (s.reg .rdi)) regs "S = 16",
      atStop e "LayerPre.df" dfB regs] }

end

end Rows

end ProverX64V3Clmul.Runtime.RealRun
