import ProverAsm.Wave0.Cert.RelCert

/-!
# The statics (depends on the pinned lists)

`da_facts`: each of the 17 statics holds its items at its address.
-/

namespace Wave0.Cert

noncomputable section

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge
open ProverAsm.Statement ProverAsm.Statement.X64 Wave0.Host

/-! ## The statics -/

def daT : List RTab := proverData.zip data0

#kernel_eq da_eq : pinnedSpec.dataSecs.zip lay0.dataAddrs = daT

/-- The address of the external word `l` of the static `s` at `o`. -/
def xaK (s : Label) (o : Nat) (l : Label) : Option Nat :=
  match proverStaticExtWords.find? fun w => Nat.beq (labelKey w.static) (labelKey s) && Nat.beq w.offset o &&
      Nat.beq (labelKey w.target) (labelKey l) with
  | some w => targetK sy0 ph0 imgSize w
  | none => none

theorem static_words : pinnedSpec.staticExtWords = proverStaticExtWords := rfl

theorem xaK_eq {s : Label} {o : Nat} {l : Label} {v : Nat} (h : xaK s o l = some v) :
    x64StaticExtAddr pinnedSpec elf0 s o l = some v := by
  have hb : ∀ a b : Label, (a == b) = Nat.beq (labelKey a) (labelKey b) := by
    intro a b
    rw [Bool.eq_iff_iff, beq_iff_eq, natBeq]
    exact ⟨congrArg labelKey, labelKey_inj⟩
  unfold xaK at h
  unfold x64StaticExtAddr
  have e : (pinnedSpec.staticExtWords.find? fun w => w.static == s && w.offset == o && w.target == l) =
      proverStaticExtWords.find? fun w => Nat.beq (labelKey w.static) (labelKey s) && Nat.beq w.offset o &&
        Nat.beq (labelKey w.target) (labelKey l) := by
    rw [static_words]
    refine congrArg (fun p => proverStaticExtWords.find? p) (funext fun w => ?_)
    rw [hb, hb]
    rfl
  rw [e]
  split at h
  · rename_i w hw
    rw [hw, Option.bind_some, target_eq img0 sym0_key h]
    rfl
  · cases h

theorem data_mono {elf : File} {B : Nat} {lk : Label → Option Nat} {xa xb : Nat → Label → Option Nat}
    (h : ∀ o l v, xa o l = some v → xb o l = some v) {mem : List UInt8} {va off : Nat} {i : RelroItem}
    (hi : dataItemOk elf B lk xa mem va off i = true) : dataItemOk elf B lk xb mem va off i = true := by
  cases i with
  | bytes bs => exact hi
  | rel32 l => exact hi
  | sym l =>
    simp only [dataItemOk] at hi ⊢
    cases hl : lk l with
    | some a => rw [hl] at hi; exact hi
    | none =>
      rw [hl] at hi
      cases hx : xa (off - va) l with
      | none => rw [hx] at hi; cases hi
      | some v =>
        rw [hx] at hi
        rw [h _ _ _ hx]
        exact hi

def daP (x : RTab) (l : Nat × Nat × Nat) : Bool :=
  Nat.beq (labelKey x.1.1) l.1 && Nat.beq x.2 l.2.1 && Nat.beq (sizeOf x.1.2) l.2.2 &&
    dataOk elf0 imgTree imgSize B0 (lkT labels0) (xaK x.1.1) x.2 x.1.2

#kernel_true da_all : all2 daP daT daLit

theorem da_facts {x : RTab} (hx : x ∈ pinnedSpec.dataSecs.zip lay0.dataAddrs) :
    dataOk elf0 imgTree imgSize B0 (lkT labels0) (x64StaticExtAddr pinnedSpec elf0 x.1.1) x.2 x.1.2 = true := by
  rw [da_eq] at hx
  obtain ⟨l, h⟩ := all2_mem da_all x hx
  simp only [daP, Bool.and_eq_true] at h
  have h4 := h.2
  unfold dataOk at h4 ⊢
  split at h4
  · cases h4
  rename_i f mem hp
  simp only [Bool.and_eq_true] at h4 ⊢
  exact ⟨h4.1, items_mono (fun o i => data_mono fun o l v => xaK_eq) h4.2⟩

theorem da_lit : (pinnedSpec.dataSecs.zip lay0.dataAddrs).map (fun x => (labelKey x.1.1, x.2, sizeOf x.1.2)) = daLit := by
  rw [da_eq]
  refine all2_eq (fun x l h => ?_) da_all
  simp only [daP, Bool.and_eq_true] at h
  exact Prod.ext (Nat.eq_of_beq_eq_true h.1.1.1) (Prod.ext (Nat.eq_of_beq_eq_true h.1.1.2) (Nat.eq_of_beq_eq_true h.1.2))

#print axioms da_facts

end

end Wave0.Cert
