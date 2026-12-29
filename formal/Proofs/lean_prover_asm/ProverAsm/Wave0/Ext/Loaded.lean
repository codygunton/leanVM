module

public import ProverAsm.Wave0.NoCode
import Elf.X64.ExtLayout
import Elf.X64.Linear
import all ProverAsm.LinkedX64
import all ProverAsm.LinkedRelro

/-!
# The model at the loaded addresses (a held proposal, untrusted)

The checker works on the file at its link-time addresses and stays so. `loadLay lay bias` is the SAME accepted layout, each
address moved by the load bias: no size, no code and no table changes. `loadSec` moves the extension's sections too. Two
kinds of label do not move, because they are no address in the image: the `@DTPOFF` windows (offsets from the thread
pointer), and a weak symbol that nobody defines (`0`).

`loaded_code`: each directive of each checked function is at its link-time address plus the bias. `allPlaced_loaded` and
`linkedPlaces_loaded`: the two conditions of the end statements hold there. The end statements are for every host, so no
proof of the code changes with the address.
-/

namespace Wave0.External

open NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.X64 Wave0.Instance
open ProverX64V3Clmul.Execute.ExecOnce (rel32_defined)

@[expose] public section

/-- **The accepted layout at the load bias.** -/
def loadLay (lay : X64ElfLayout) (bias : Nat) : X64ElfLayout :=
  { lay with
    codeAddrs := lay.codeAddrs.map (· + bias)
    rodataAddrs := lay.rodataAddrs.map (· + bias)
    gotAddrs := lay.gotAddrs.map fun g => (g.1, g.2 + bias)
    relroAddrs := lay.relroAddrs.map (· + bias)
    dataAddrs := lay.dataAddrs.map (· + bias) }

/-- An extension section at the load bias. The link-time address of a library's function is its loaded one less the bias,
modulo `2 ^ 64`, so this gives back the loaded one. -/
def loadSec (loaded : Label → Option Nat) (bias : Nat) (s : FlatSec Instr ConstExpr) : FlatSec Instr ConstExpr :=
  if (headOf s).any (fun l => proverWeakSyms.contains l && (loaded l).isNone) then s
  else { s with vaddr := (s.vaddr + bias) % 2 ^ 64 }

/-- **The bias is a page's multiple and nothing wraps around**: the image is below `2 ^ 32` and the bias at most
`2 ^ 64 - 2 ^ 32`. An executed check. -/
def loadOk (lay : X64ElfLayout) (bias : Nat) : Bool :=
  decide (bias % 4096 = 0) && decide (bias + 2 ^ 32 ≤ 2 ^ 64) && lay.dataAddrs.all fun a => decide (a < 2 ^ 32)

variable {lay : X64ElfLayout} {X X' : List (FlatSec Instr ConstExpr)} {bias : Nat} {bs : ByteArray}

theorem getD_shift (l : List Nat) (b : Nat) {i : Nat} (hi : i < l.length) :
    (l.map (· + b)).getD i 0 = l.getD i 0 + b := by
  simp [List.getD, hi]

theorem ofNat_shift (a b : Nat) : Int64.ofNat (a + b) = Int64.ofNat a + Int64.ofNat b := by
  apply Int64.toBitVec_inj.mp
  rw [Int64.toBitVec_add]
  exact BitVec.ofNat_add _ _

/-- **The same code, moved by the bias.** -/
theorem loaded_code (hX : lay.structuralOkExt proverX64ElfSpec X = true)
    (hX' : (loadLay lay bias).structuralOkExt proverX64ElfSpec X' = true) {f : String × Program} (hf : f ∈ proverFunctions) :
    ∃ k k', @Placed (mkX64HostExt proverX64ElfSpec lay X hX) f.2 k ∧
      @Placed (mkX64HostExt proverX64ElfSpec (loadLay lay bias) X' hX') f.2 k' ∧ ∀ j ≤ f.2.length,
        @Host.addrOf (mkX64HostExt proverX64ElfSpec (loadLay lay bias) X' hX') (k' + j) =
          @Host.addrOf (mkX64HostExt proverX64ElfSpec lay X hX) (k + j) + Int64.ofNat bias := by
  rw [← spec_code] at hf
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf
  obtain ⟨k, hP, ha⟩ := X64ElfLayout.structuralOkExt_addrOf proverX64ElfSpec lay X hX hi
  obtain ⟨k', hP', ha'⟩ := X64ElfLayout.structuralOkExt_addrOf proverX64ElfSpec (loadLay lay bias) X' hX' hi
  refine ⟨k, k', hP, hP', fun j hj => ?_⟩
  have hlen : i < lay.codeAddrs.length := by
    have h := hX
    simp only [X64ElfLayout.structuralOkExt, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h
    omega
  have e : (loadLay lay bias).codeAddrs.getD i 0 = lay.codeAddrs.getD i 0 + bias := getD_shift _ _ hlen
  rw [ha' j hj, ha j hj, e, ← ofNat_shift]
  congr 1
  show _ + codeOffset _ (lay.instrSizes.getD i []) j = _
  omega

/-- A label of a checked function is moved by the bias. -/
theorem loaded_codeLabel (hX : lay.structuralOkExt proverX64ElfSpec X = true)
    (hX' : (loadLay lay bias).structuralOkExt proverX64ElfSpec X' = true) {f : String × Program} (hf : f ∈ proverFunctions)
    {l : Label} (hl : (.label l : Directive) ∈ f.2) :
    @Kraken.Labels.label! (@instLabelsOfHost (mkX64HostExt proverX64ElfSpec (loadLay lay bias) X' hX')) l =
      @Kraken.Labels.label! (@instLabelsOfHost (mkX64HostExt proverX64ElfSpec lay X hX)) l + Int64.ofNat bias := by
  obtain ⟨k, k', hP, hP', ha⟩ := loaded_code hX hX' hf
  obtain ⟨d, hd, e⟩ := List.mem_iff_getElem.mp hl
  have h1 := @Placed.label (mkX64HostExt proverX64ElfSpec lay X hX) _ _ hP d l (by rw [List.getElem?_eq_getElem hd, e])
  have h2 := @Placed.label (mkX64HostExt proverX64ElfSpec (loadLay lay bias) X' hX') _ _ hP' d l
    (by rw [List.getElem?_eq_getElem hd, e])
  rw [h1, h2, ha d (by omega)]

/-- **`AllPlaced` at the loaded addresses**: from the structural check of the moved layout alone. -/
theorem allPlaced_loaded (hX' : (loadLay lay bias).structuralOkExt proverX64ElfSpec X' = true) :
    @AllPlaced (mkX64HostExt proverX64ElfSpec (loadLay lay bias) X' hX') := allPlaced_ext hX'

theorem tableAlign_page (l : Label) : tableAlign l ∣ 4096 := by
  unfold tableAlign
  split
  · decide
  · split
    · decide
    · split <;> decide

/-- **`LinkedPlaces` at the loaded addresses**, from the checker's acceptance at the link-time ones. What changes:

- `near`, `apart`: differences of addresses, so the bias goes out;
- `placed`: the alignments divide the page size, so a bias of whole pages keeps them; the end stays below `2 ^ 64` by
  `loadOk`;
- `statics`: an address stays above `0` because nothing wraps around. -/
theorem linkedPlaces_loaded (hok : verifyX64Elf proverX64ElfSpec bs lay = .ok ())
    (hX : lay.structuralOkExt proverX64ElfSpec X = true)
    (hX' : (loadLay lay bias).structuralOkExt proverX64ElfSpec X' = true) (hb : loadOk lay bias = true) :
    @LinkedPlaces (@instLabelsOfHost (mkX64HostExt proverX64ElfSpec (loadLay lay bias) X' hX')) := by
  have L := linkedPlaces_ext hok hX
  simp only [loadOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hb
  obtain ⟨⟨hp, hw⟩, hdat⟩ := hb
  have hlenR := relro_length hok
  -- a relocated table: its two addresses
  have hR : ∀ t ∈ proverRelro, ∃ a, a + (t.2.map RelroItem.size).sum < 2 ^ 31 ∧
      @Kraken.Labels.label! (@instLabelsOfHost (mkX64HostExt proverX64ElfSpec lay X hX)) t.1 = Int64.ofNat a ∧
      @Kraken.Labels.label! (@instLabelsOfHost (mkX64HostExt proverX64ElfSpec (loadLay lay bias) X' hX')) t.1 =
        Int64.ofNat (a + bias) := by
    intro t ht
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (relro_mem ht)
    refine ⟨lay.relroAddrs.getD j 0, relro_low hok spec_rel32 hj, structuralOkExt_relro hX j hj, ?_⟩
    rw [structuralOkExt_relro hX' j hj]
    exact congrArg _ (getD_shift _ _ (by omega))
  have nat1 : ∀ {a : Nat}, a < 2 ^ 32 → (Int64.ofNat a).toBitVec.toNat = a := fun h => by
    rw [Int64.toBitVec_ofNat', BitVec.toNat_ofNat]; omega
  have nat2 : ∀ {a : Nat}, a < 2 ^ 32 → (Int64.ofNat (a + bias)).toBitVec.toNat = a + bias := fun h => by
    rw [Int64.toBitVec_ofNat', BitVec.toNat_ofNat]; omega
  refine @LinkedPlaces.mk (@instLabelsOfHost (mkX64HostExt proverX64ElfSpec (loadLay lay bias) X' hX')) ?_ ?_ ?_ ?_
  · intro t ht l hl
    obtain ⟨a, -, e1, e2⟩ := hR t ht
    have h := @LinkedPlaces.near (@instLabelsOfHost (mkX64HostExt proverX64ElfSpec lay X hX)) L t ht l hl
    have hs : @Kraken.Labels.label! (@instLabelsOfHost (mkX64HostExt proverX64ElfSpec (loadLay lay bias) X' hX')) l =
        @Kraken.Labels.label! (@instLabelsOfHost (mkX64HostExt proverX64ElfSpec lay X hX)) l + Int64.ofNat bias := by
      rcases rel32_defined ht hl with ⟨f, hf, hl⟩ | ⟨r, hr, rfl⟩
      · exact loaded_codeLabel hX hX' hf hl
      · have hr : r ∈ proverX64ElfSpec.rodataSecs := by
          rw [spec_rodata]
          exact List.mem_append_left _ hr
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
        have hlen : j < lay.rodataAddrs.length := by
          have h := hX
          simp only [X64ElfLayout.structuralOkExt, Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, h⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h
          omega
        rw [structuralOkExt_rodata hX' j hj, structuralOkExt_rodata hX j hj, ← ofNat_shift]
        exact congrArg _ (getD_shift _ _ hlen)
    rw [e1] at h
    rw [hs, e2, ofNat_shift, Int64.toBitVec_add, Int64.toBitVec_add]
    generalize (@Kraken.Labels.label! (@instLabelsOfHost (mkX64HostExt proverX64ElfSpec lay X hX)) l).toBitVec = x at h ⊢
    generalize (Int64.ofNat a).toBitVec = y at h ⊢
    generalize (Int64.ofNat bias).toBitVec = z
    rw [show x + z - (y + z) = x - y by bv_omega]
    exact h
  · intro t ht
    obtain ⟨a, hlow, e1, e2⟩ := hR t ht
    obtain ⟨h1, h2, h3⟩ := @LinkedPlaces.placed (@instLabelsOfHost (mkX64HostExt proverX64ElfSpec lay X hX)) L t ht
    rw [e1, nat1 (by omega)] at h1 h2
    rw [e2, nat2 (by omega)]
    refine ⟨by omega, ?_, by omega⟩
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_of_mod_eq_zero h2)
      (Nat.dvd_trans (tableAlign_page _) (Nat.dvd_of_mod_eq_zero hp)))
  · intro t ht t' ht' hne
    obtain ⟨a, hlow, e1, e2⟩ := hR t ht
    obtain ⟨a', hlow', e1', e2'⟩ := hR t' ht'
    have h := @LinkedPlaces.apart (@instLabelsOfHost (mkX64HostExt proverX64ElfSpec lay X hX)) L t ht t' ht' hne
    unfold Apart at h ⊢
    rw [e1, e1', nat1 (by omega), nat1 (by omega)] at h
    rw [e2, e2', nat2 (by omega), nat2 (by omega)]
    omega
  · intro t ht
    have h0 := @LinkedPlaces.statics (@instLabelsOfHost (mkX64HostExt proverX64ElfSpec lay X hX)) L t ht
    have hd : proverX64ElfSpec.dataSecs = proverData := by simp only [proverX64ElfSpec]
    rw [← hd] at ht
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
    have hlen : j < lay.dataAddrs.length := by
      have h := hX
      simp only [X64ElfLayout.structuralOkExt, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, h⟩, _⟩, _⟩, _⟩, _⟩ := h
      omega
    have e : lay.dataAddrs.getD j 0 = lay.dataAddrs[j] := by simp [List.getD, hlen]
    have hs := hdat _ (List.getElem_mem hlen)
    rw [structuralOkExt_data hX j hj, e, nat1 hs] at h0
    rw [structuralOkExt_data hX' j hj, show (loadLay lay bias).dataAddrs.getD j 0 = _ from getD_shift _ _ hlen, e, nat2 hs]
    omega

end

end Wave0.External
