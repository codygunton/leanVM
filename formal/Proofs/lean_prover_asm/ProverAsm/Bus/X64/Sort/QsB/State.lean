module

public import ProverAsm.Bus.X64.Sort.DriftB.Fn
public import ProverAsm.Bus.X64.Sort.Med3B.Fn
public import ProverAsm.Bus.X64.Sort.QsB.Less
public import ProverAsm.Bus.X64.Sort.QsB.Le
public import ProverAsm.Bus.X64.Sort.QsB.BackLess
public import ProverAsm.Bus.X64.Sort.QsB.BackLe
import ProverAsm.Heavy

/-!
# `quicksort<&LeafBlock>`: what holds in its loop

`Ch`: a step changes only the part's words, in their order, the scratch and the frame's own words. `LS`: at the loop's head (45) with `l ≥ 33` words from `p` and the limit `e`. `small16`: from the small sort's first directive in the loop's view of the frame, where `8(%rsp)` has four bytes.
-/

namespace ProverAsm.Bus.X64.Sort.QsB

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Bus.X64.Sort.Cells ProverAsm.Bus.X64.Sort.SmallB ProverAsm.Bus.X64.Sort.DriftB

@[expose] public section

/-- **What a step may change**: the `l` words from `p`, the scratch, and the frame below its saved registers. -/
structure Ch (Z : Ctx) (A D : Abs) (p l : Nat) : Prop where
  perm : (seg D.M .v p l).Perm (seg A.M .v p l)
  others : ∀ x, Z.OkR x 1 → (∀ t < l, x ≠ .v (p + t)) → (∀ t, x ≠ .b t) → (∀ o < 48, x ≠ .f o) → (∀ o < 48, x ≠ .f4 o) → D.M x = A.M x

/-- **At the loop's head** (45). -/
structure LS [Kraken.Labels] (Z : Ctx) (K : BitVec 64 → BitVec 64) (B : Abs) (p l e : Nat) : Prop where
  l33 : 33 ≤ l
  ln : l ≤ 256
  hN : p + l ≤ Z.N
  hNB : l + 16 ≤ Z.NB
  hP : ∀ i < l, B.M (.v (p + i)) ∈ Z.P
  hK : ∀ x ∈ Z.P, B.M (.k x) = K x
  hst : Stb K (seg B.M .v p l)
  hg : B.M .g = (Kraken.label! "memcpy").toBitVec
  rsp : B.r .rsp = Z.fb + 8#64
  rbx : B.r .rbx = Z.b
  r12 : B.r .r12 = Z.v + BitVec.ofNat 64 (8 * p)
  r13 : B.r .r13 = BitVec.ofNat 64 l
  rbp : B.r .rbp = BitVec.ofNat 64 e
  f8 : B.M (.f 8) = BitVec.ofNat 64 Z.NB
  anc : B.M (.f 24) = 0#64 ∨ Z.hasAn = true ∧ B.M (.f 24) = Z.an ∧ Z.an ≠ 0#64 ∧ B.M .a ∈ Z.P ∧ ∀ i < l, (K (B.M .a)).toNat ≤ (K (B.M (.v (p + i)))).toNat

/-- **`drift::sort` sorts**, in the mode `E`, with `S` bytes of stack. -/
def DrAt [Host] (rt : Runtime) (S : Nat) (E : Bool) : Prop :=
  ∀ (Y : Ctx) (A : Abs) (K : BitVec 64 → BitVec 64) (lo n : Nat) (st : MachineState) (Q : MachineState → Prop), FnPre rt S Y A st.data → DArgs Y K A lo n E → st.pc = Kraken.label! driftLabel →
    (∀ A' st', FnPost Y A A' st.data st' → Sd Y K A A' lo n → Eventually (step1 Host.exe) Q st') → Eventually (step1 Host.exe) Q st

end

public section

variable {Z : Ctx} {K : BitVec 64 → BitVec 64} {A B C D : Abs} {p l a : Nat}

theorem Ch.rfl' : Ch Z A A p l := ⟨List.Perm.refl _, fun _ _ _ _ _ _ ↦ rfl⟩

theorem Ch.trans (h1 : Ch Z A B p l) (h2 : Ch Z B C p l) : Ch Z A C p l :=
  ⟨h2.perm.trans h1.perm, fun x i1 i2 i3 i4 i5 ↦ (h2.others x i1 i2 i3 i4 i5).trans (h1.others x i1 i2 i3 i4 i5)⟩

/-- A change of a part is one of the whole. -/
theorem Ch.sub {p' l' : Nat} (h : Ch Z A B p' l') (h1 : p ≤ p') (h2 : p' + l' ≤ p + l) (hN : p + l ≤ Z.N) : Ch Z A B p l := by
  have sp : ∀ M : Loc → BitVec 64, seg M .v p l = seg M .v p (p' - p) ++ (seg M .v p' l' ++ seg M .v (p' + l') (p + l - (p' + l'))) := fun M ↦ by
    conv => lhs; rw [show l = (p' - p) + (l' + (p + l - (p' + l'))) by omega, seg_add, seg_add]
    rw [show p + (p' - p) = p' by omega]
  have ho : ∀ i, i < p' ∨ p' + l' ≤ i → i < Z.N → B.M (.v i) = A.M (.v i) := fun i hi hN ↦ h.others _ hN (fun t ht ↦ by simp only [ne_eq, Loc.v.injEq]; omega) (by simp) (by simp) (by simp)
  refine ⟨?_, fun x i1 i2 i3 i4 i5 ↦ h.others x i1 (fun t ht ↦ ?_) i3 i4 i5⟩
  · rw [sp B.M, sp A.M, seg_congr (M := A.M) (M' := B.M) (lo := p) (n := p' - p) fun i hi ↦ ho _ (by omega) (by omega), seg_congr (M := A.M) (M' := B.M) (lo := p' + l') (n := p + l - (p' + l')) fun i hi ↦ ho _ (by omega) (by omega)]
    exact List.Perm.append_left _ (h.perm.append_right _)
  · have := i2 (p' + t - p) (by omega)
    rwa [show p + (p' + t - p) = p' + t by omega] at this

/-- **Two sorted parts whose keys do not cross** are one sorted part. -/
theorem srt_parts (h1 : Srt K (seg D.M .v p a)) (h2 : Srt K (seg D.M .v (p + a) (l - a))) (ha : a ≤ l) (h : ∀ x ∈ seg D.M .v p a, ∀ y ∈ seg D.M .v (p + a) (l - a), (K x).toNat < (K y).toNat) : Srt K (seg D.M .v p l) := by
  rw [show l = a + (l - a) by omega, seg_add]
  exact srt_append h1 h2 h

/-- Words with one key that stand in the order of their addresses are sorted. -/
theorem srt_eq {L : List (BitVec 64)} (h : Stb K L) (he : ∀ x ∈ L, ∀ y ∈ L, (K x).toNat = (K y).toNat) : Srt K L :=
  List.Pairwise.imp_of_mem (fun {x y} hx hy h ↦ .inr ⟨he x hx y hy, h (he x hx y hy)⟩) h

variable [Host] {rt : Runtime} {k k8 S Sc N : Nat} {m : MachineData} {R : BitVec 64} {lo n : Nat} {E : Bool} {Q : MachineState → Prop}

set_option maxHeartbeats 1000000 in
/-- **A call of `drift::sort`.** -/
theorem callD {F : Nat} (hq : DrAt rt Sc E) (hb : Body rt S F Z R m) (hS : Sc + F ≤ S) (hF : F % 16 = 0) (h8 : 8 ≤ Z.q) (h1 : 8 ≤ Z.h1 ∨ Z.h2 = 0) {st : MachineState} (hR : Rel Z B m st.data) (hpc : st.pc = Kraken.label! driftLabel)
    (hsp : B.r .rsp = Z.fb) (hg : B.M .g = (Kraken.label! "memcpy").toBitVec) (a : DArgs Z K B lo n E)
    (cont : ∀ D st', Rel Z D m st'.data → st'.pc = retOf st.data → D.r .rsp = Z.fb + 8#64 → (∀ r, calleeSaved r = true → D.r r = B.r r) → Sd Z K B D lo n → (∀ l, Z.OkR l 1 → (∀ i, l ≠ .v i) → (∀ i, l ≠ .b i) → l ≠ .f 0 → D.M l = B.M l) →
      Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  obtain ⟨C, h1', h2, h3, h4, h5, -, h6⟩ := hb.call hR hsp hg (Sc := Sc) hS hF none (by simp)
  have hv := a.hv
  have cs : seg C.M .v lo n = seg B.M .v lo n := seg_congr fun i hi ↦ h3 _ (by omega)
  refine hq _ C K lo n st Q h1' ⟨a.n21, a.hn, a.hv, a.hb, fun i hi ↦ by rw [h3 _ (by omega)]; exact a.hP i hi, fun p hp ↦ (h5 p hp).trans (a.hK p hp), by rw [cs]; exact a.hst, (h2 _).trans a.rdi, (h2 _).trans a.rsi, (h2 _).trans a.rdx, (h2 _).trans a.rcx, by rw [h2]; exact a.eager⟩ hpc fun A' st' p sd ↦ ?_
  obtain ⟨q1, D, q2, q3, q4, q5, q6⟩ := h6 A' st' p
  have ds : seg D.M .v lo n = seg A'.M .v lo n := seg_congr fun i hi ↦ q4 _ (by omega)
  refine cont D st' q2 q1 (by rw [q3, p.rsp, h2, hsp]) (fun r hr ↦ by rw [q3, p.saved r hr, h2]) ⟨by rw [ds]; exact sd.srt, by rw [ds, ← cs]; exact sd.perm, fun i hi h ↦ by rw [q4 i hi, sd.out i hi h, h3 i hi]⟩ fun l hl n1 n2 n3 ↦ q6 l hl n1 n2 n3 (fun i hi he ↦ ?_) fun i hi he ↦ ?_
  · subst he; have := hl.2.1; omega
  · subst he; have h9 := hl.1; have h10 := hl.2; omega

set_option maxHeartbeats 1000000 in
/-- **The small sort from the loop.** -/
theorem small16 (hp : Placed ProverX64V3Clmul.Bus.LeafLeafBlockClosure05.code k) (hp8 : Placed ProverX64V3Clmul.Bus.LeafLeafBlockClosure02.code k8) (hb : Body rt S 96 Z R m) (hS : 168 ≤ S) (hh2 : Z.h2 = 0) (hq : Z.q = 16) (hrq : (Z.requ 104).requ 16 = Z) (c : SmallPre Z K B p l)
    {st : MachineState} (hR : Rel Z B m st.data) (hpc : st.pc = Host.addrOf (k + 17)) (cont : ∀ D st', Rel Z D m st'.data → st'.pc = Host.addrOf (k + 689) → Ch Z B D p l → Srt K (seg D.M .v p l) → D.r .rsp = B.r .rsp → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have hF : Z.F = 104 := hb.F'
  obtain ⟨B1, e1, e2, e3⟩ := hR.requ hb 104
  have hv := c.hv
  have vv : ∀ i < Z.N, B1.M (.v i) = B.M (.v i) := fun i hi ↦ e3 _ rfl hi
  have ss : seg B1.M .v p l = seg B.M .v p l := seg_congr fun i hi ↦ vv _ (by omega)
  refine small_sorted (Z := Z.requ 104) hp hp8 (hb.requ 104) hS hh2 (Nat.le_refl _) (K := K) (lo := p) (n := l) ⟨c.hn, c.hv, c.hb, fun i hi ↦ by rw [vv _ (by omega)]; exact c.hP i hi, fun x hx ↦ (e3 (.k x) rfl ⟨rfl, hx⟩).trans (c.hK x hx), by rw [ss]; exact c.hst, (e2 _).trans c.hsp, (e2 _).trans c.h15, (e2 _).trans c.h14, (e2 _).trans c.hbx, (e3 .g rfl rfl).trans c.hg⟩ e1 hpc fun D st' hR2 hpc2 d ↦ ?_
  obtain ⟨D1, f1, f2, f3⟩ := hR2.requ (hb.requ 104) 16
  rw [hrq] at f1
  have wv : ∀ i < Z.N, D1.M (.v i) = D.M (.v i) := fun i hi ↦ f3 _ rfl hi
  have sd : seg D1.M .v p l = seg D.M .v p l := seg_congr fun i hi ↦ wv _ (by omega)
  refine cont D1 st' f1 hpc2 ⟨by rw [sd, ← ss]; exact d.perm, fun x i1 i2 i3 i4 i5 ↦ ?_⟩ (by rw [sd]; exact d.srt) ((f2 _).trans (d.rsp.trans (e2 _)))
  cases x with
  | b i => exact absurd rfl (i3 i)
  | f4 o => exact absurd rfl (i5 o (by have := i1.2.1; omega))
  | f1 o => have h9 := i1.1; have h10 := i1.2; omega
  | f o =>
    have h48 : 48 ≤ o := Nat.le_of_not_lt fun h ↦ i4 o h rfl
    have h11 := i1.1; have h12 := i1.2.1
    have ok : (Z.requ 104).OkR (.f o) 1 := ⟨h11, h12, .inr (by show Z.h2 ≤ o; omega), .inl (by show o + 8 * 1 ≤ 104; omega)⟩
    rw [f3 _ rfl ok, d.others _ ok i2 i3 i4 i5, e3 _ rfl i1]
  | v i => rw [f3 (.v i) rfl i1, d.others (.v i) i1 i2 i3 i4 i5, e3 (.v i) rfl i1]
  | k x => rw [f3 (.k x) rfl i1, d.others (.k x) i1 i2 i3 i4 i5, e3 (.k x) rfl i1]
  | a => rw [f3 .a rfl i1, d.others .a i1 i2 i3 i4 i5, e3 .a rfl i1]
  | g => rw [f3 .g rfl i1, d.others .g i1 i2 i3 i4 i5, e3 .g rfl i1]

end

#guard_axioms callD
#guard_axioms small16

end ProverAsm.Bus.X64.Sort.QsB
