module

public import ProverAsm.P02CertSrc.OldFn
public import ProverAsm.P02CertSrc.OldSplit
public import ProverAsm.P02CertSrc.OldGot
import all ProverAsm.P02CertSrc.OldFn
public import ProverAsm.P02CertSrc.FrozenP02
import ProverAsm.Heavy

/-!
# The old search over each function of the file

`scan_fn`: at the certificate's address of a pinned function, the old checker's `scanX64Func` on the whole file returns the certificate's sizes, and it records exactly the slots and the tables that the code names, each at the certificate's address.

`fnForm` is the test that it needs of a function, on the pinned code and the sizes alone.
-/

namespace ProverAsm.P02CertSrc

open NativeRustc.Binary.Elf64 NativeRustc.Binary.X64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime ProverAsm.Runtime.X64

@[expose] public section

/-- The search reads each operand of the function, the sizes fit the code, and the piece of the file that the search takes is long enough. -/
def fnForm (g : FnAt) : Bool :=
  g.1.2.all (fun | .instr e => readForm e | .label _ => true | .align _ _ => true | _ => false) && instrSizesFit g.1.2 g.2.2 && Nat.ble (g.2.2.foldl (· + ·) 0) (g.1.2.length * 16 + 64) && Nat.blt 0 (g.2.2.foldl (· + ·) 0)

end

public section

variable {bs : ByteArray} {fs : List FnAt} {ts : List TabAt} {Xs : List (FlatSec Instr ConstExpr)} {k top : Nat} {f : File}

/-- The sizes of the layout are the ones that the matcher returned. -/
private theorem own_of_fit : ∀ {ds : _root_.Program} {as : List Nat}, (∀ d ∈ ds, sizedByLayout d = true ∨ ∃ l, d = .label l) → instrSizesFit ds as = true → ownSizes ds (instrSizeList ds as) = as
  | [], as, _, h => by
    simp only [instrSizesFit, Bool.and_eq_true, beq_iff_eq] at h
    rw [List.length_eq_zero_iff.mp h.1.symm]
    rfl
  | d :: ds, as, hd, h => by
    have ih := fun as ↦ own_of_fit (ds := ds) (as := as) fun d hm ↦ hd d (List.mem_cons_of_mem _ hm)
    rcases hd d List.mem_cons_self with hs | ⟨l, rfl⟩
    · cases as with
      | nil => simp [instrSizesFit, hs] at h
      | cons a as =>
        have h' : instrSizesFit ds as = true ∧ 0 < a := by
          simp only [instrSizesFit, hs, List.filter_cons_of_pos, List.length_cons, List.all_cons, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Nat.add_right_cancel_iff] at h ⊢
          exact ⟨⟨h.1, h.2.2⟩, h.2.1⟩
        have e : instrSizeList (d :: ds) (a :: as) = a :: instrSizeList ds as := by
          rw [instrSizeList, ite_eq_left hs, Nat.max_eq_right h'.2]
        have e2 : ownSizes (d :: ds) (a :: instrSizeList ds as) = a :: ownSizes ds (instrSizeList ds as) := by
          cases d <;> first | rfl | cases hs
        rw [e, e2, ih as h'.1]
    · have e : instrSizeList (.label l :: ds) as = 1 :: instrSizeList ds as := by cases as <;> rfl
      rw [e]
      exact ih as h

private theorem foldl_sum : ∀ (l : List Nat) (a : Nat), l.foldl (· + ·) a = a + l.sum
  | [], a => (Nat.add_zero a).symm
  | x :: l, a => by rw [List.foldl_cons, foldl_sum, List.sum_cons, Nat.add_assoc]

/-- The piece that the search takes begins with the function's bytes. -/
theorem slice_scan (hd : f.loadSegmentsDisjoint = true) {va n cap : Nat} {bs : ByteArray} (hv : f.vaddrToSlice va n = some bs) (hn : 0 < n) (hc : n ≤ cap) :
    ∃ seg t, f.findLoadSegment va 1 = some seg ∧ sliceBytes f.bytes (seg.pOffset + (va - seg.pVaddr)) (min (min (seg.pVaddr + seg.pFilesz - va) (f.bytes.size - (seg.pOffset + (va - seg.pVaddr)))) cap) = some t ∧
      bs = t.extract 0 bs.size := by
  have hz := slice_size hv
  unfold File.vaddrToSlice at hv
  cases hp : f.findLoadSegment va n with
  | none => rw [hp] at hv; cases hv
  | some p =>
    rw [hp] at hv
    unfold File.findLoadSegment at hp
    have pm := List.mem_of_find?_eq_some hp
    have pc := List.find?_some hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at pc
    have hq : f.findLoadSegment va 1 = some p := by
      cases hq : f.findLoadSegment va 1 with
      | none =>
        unfold File.findLoadSegment at hq
        have := List.find?_eq_none.mp hq p pm
        simp only [Bool.and_eq_true, decide_eq_true_eq] at this
        omega
      | some q =>
        unfold File.findLoadSegment at hq
        have qc := List.find?_some hq
        simp only [Bool.and_eq_true, decide_eq_true_eq] at qc
        rw [seg_unique hd pm (List.mem_of_find?_eq_some hq) (x := va) (y := va) (by omega) (by omega) (by omega) (by omega) rfl]
    unfold sliceBytes at hv ⊢
    dsimp only at hv
    rw [ite_eq_left (by omega)] at hv
    obtain rfl := Option.some.inj hv
    refine ⟨p, _, hq, ite_eq_left (by omega), ?_⟩
    rw [hz, ByteArray.extract_extract]
    congr 1
    omega

/-- **The old search at a pinned function's address in the certificate.** -/
theorem scan_fn (F : LinkedFileFacts bs fs ts Xs k top) (hf : NativeRustc.Binary.Elf64.parse bs = .ok f) {g : FnAt} (hg : g ∈ fs) (hw : TlsPair.pairsWhole g.1.2 = true) (hc : hasCode (fnSec g) = true) (hr : fnForm g = true) :
    ∃ cs gs rs, OldElf.scanX64Func f g.2.1 g.1.2 = .ok (g.2.2, cs, gs, rs) ∧ Found (layoutAddr (specOf fs ts) (layOf fs ts) Xs) (symsRead g.1.2) (tabsRead g.1.2) gs rs := by
  unfold fnForm at hr
  simp only [Bool.and_eq_true] at hr
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hr
  obtain ⟨-, -, b, ns, hv, hC, hs, he⟩ := F.code f hf (fnSec g) (List.mem_append_left _ (List.mem_map.mpr ⟨g, hg, rfl⟩)) hc
  have hd : f.loadSegmentsDisjoint = true := (Bool.and_eq_true_iff.mp (Frozen.relocs_of (F.images f hf).1)).2
  have e : ns = g.2.2 := by
    have h5 : ownSizes g.1.2 (instrSizeList g.1.2 ns) = ns := hC.fits.2
    rw [← h5, show instrSizeList g.1.2 ns = instrSizeList g.1.2 g.2.2 from he]
    refine own_of_fit (fun d hd ↦ ?_) h2
    have := List.all_eq_true.mp h1 d hd
    cases d with
    | instr e => exact .inl rfl
    | label l => exact .inr ⟨l, rfl⟩
    | align a p => exact .inl rfl
    | _ => cases this
  subst e
  have hl : (fnSec g).byteLen = g.2.2.foldl (· + ·) 0 := rfl
  obtain ⟨seg, t, q1, q2, q3⟩ := slice_scan hd (cap := g.1.2.length * 16 + 64) hv (hl ▸ Nat.le_of_ble_eq_true h4) (hl ▸ Nat.le_of_ble_eq_true h3)
  obtain ⟨cs, gs, rs, r1, r2⟩ := scan_function (f := f) q3 hC hw (fun e he ↦ List.all_eq_true.mp h1 _ he) (by rw [slice_size hv, hs])
  refine ⟨cs, gs, rs, ?_, r2⟩
  unfold OldElf.scanX64Func
  change f.findLoadSegment g.2.1 1 = some seg at q1
  rw [q1]
  dsimp only
  change sliceBytes f.bytes (seg.pOffset + (g.2.1 - seg.pVaddr)) (min (min (seg.pVaddr + seg.pFilesz - g.2.1) (f.bytes.size - (seg.pOffset + (g.2.1 - seg.pVaddr)))) _) = some t at q2
  rw [q2]
  exact r1

end

#guard_axioms scan_fn

end ProverAsm.P02CertSrc
