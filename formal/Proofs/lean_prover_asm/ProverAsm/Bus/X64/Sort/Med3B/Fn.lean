module

public import ProverAsm.Bus.X64.Sort.Cells.Fn
public import ProverAsm.Bus.X64.Sort.Cells.Shift
public import Bridge.ProverX64V3Clmul.Code.Bus.LeafLeafBlockClosure0
public meta import ProverAsm.Bus.X64.Sort.Cells.Ev
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafLeafBlockClosure0
import ProverAsm.Heavy

/-!
# `median3_rec<&LeafBlock>`

`MedAt`: of three places of the slice, each with `n` words from it on, the function gives the place of a word of theirs, and it changes no word of the slice and of the scratch. Which one it is does not matter to the sort. `med_fn`: for fewer than `8 ^ (d + 1)` words,
with `64` bytes of stack a level.
-/

namespace ProverAsm.Bus.X64.Sort.Med3B

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Bus.X64.Sort.Cells
open ProverX64V3Clmul.Bus.LeafLeafBlockClosure0

@[expose] public section

def rsI : List Rg := [{ c := 9, al := [((.reg .rsp), 64), ((.bin .sub .W64 (.reg .rsp) (.lit 8)), 56), ((.bin .sub .W64 (.bin .sub .W64 (.reg .rsp) (.lit 8)) (.lit 8)), 48), ((.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.reg .rsp) (.lit 8)) (.lit 8)) (.lit 8)), 40), ((.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.reg .rsp) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)), 32), ((.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.reg .rsp) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)), 24), ((.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.reg .rsp) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)), 16), ((.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.reg .rsp) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)), 8), ((.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.reg .rsp) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)), 0)] }]
def rsB : List Rg := [{ c := 9, al := [(.reg .rsp, 8), (.bin .sub .W64 (.reg .rsp) (.lit 8), 0)] }]
def rsO : List Rg := [{ c := 9, al := [((.reg .rsp), 8), ((.bin .add .W64 (.lit 8) (.reg .rsp)), 16), ((.bin .add .W64 (.bin .add .W64 (.lit 8) (.reg .rsp)) (.lit 8)), 24), ((.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.lit 8) (.reg .rsp)) (.lit 8)) (.lit 8)), 32), ((.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.lit 8) (.reg .rsp)) (.lit 8)) (.lit 8)) (.lit 8)), 40), ((.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.lit 8) (.reg .rsp)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)), 48), ((.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.lit 8) (.reg .rsp)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)), 56), ((.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.lit 8) (.reg .rsp)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)), 64)] }, { ro := true, al := [(.reg .rdi, 0)] }, { ro := true, al := [(.reg .rbx, 0)] }, { ro := true, al := [(.reg .r14, 0)] },
  { ro := true, al := [(.bin .add .W64 (.load 1 0 8) (.lit 32), 0)] }, { ro := true, al := [(.bin .add .W64 (.load 2 0 8) (.lit 32), 0)] }, { ro := true, al := [(.bin .add .W64 (.load 3 0 8) (.lit 32), 0)] }]

/-- The label of `median3_rec<&LeafBlock>`. -/
def medLabel : Kraken.Label := "_RINvNtNtNtNtCskADBYZwJmSU_4core5slice4sort6shared5pivot11median3_recRNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul4leaf9LeafBlockNCINvMNtCsgFX3jaOk65H_5alloc5sliceSB14_11sort_by_keyjNCNCNvB17_12build_leavess3_0s_0E0EB19_"

/-- **`median3_rec`'s arguments**: three places with `n` words each, all in the words `lo` to `hi`. -/
structure MArgs (Y : Ctx) (A : Abs) (lo hi a b c n : Nat) : Prop where
  ha : lo ≤ a ∧ a + n ≤ hi ∧ a < hi
  hb : lo ≤ b ∧ b + n ≤ hi ∧ b < hi
  hc : lo ≤ c ∧ c + n ≤ hi ∧ c < hi
  hN : hi ≤ Y.N
  hP : ∀ i, lo ≤ i → i < hi → A.M (.v i) ∈ Y.P
  rdi : A.r .rdi = Y.v + BitVec.ofNat 64 (8 * a)
  rsi : A.r .rsi = Y.v + BitVec.ofNat 64 (8 * b)
  rdx : A.r .rdx = Y.v + BitVec.ofNat 64 (8 * c)
  rcx : A.r .rcx = BitVec.ofNat 64 n

/-- **`median3_rec` gives the place of a word** for fewer than `N` words. -/
def MedAt [Host] (rt : Runtime) (S N : Nat) : Prop :=
  ∀ (Y : Ctx) (A : Abs) (lo hi a b c n : Nat) (st : MachineState) (Q : MachineState → Prop), FnPre rt S Y A st.data → n < N → MArgs Y A lo hi a b c n → st.pc = Kraken.label! medLabel →
    (∀ A' st' r, FnPost Y A A' st.data st' → lo ≤ r → r < hi → A'.r .rax = Y.v + BitVec.ofNat 64 (8 * r) → (∀ i < Y.N, A'.M (.v i) = A.M (.v i)) → Eventually (step1 Host.exe) Q st') → Eventually (step1 Host.exe) Q st

end

public section

sym_walk w0 := run code jumpTargets [36] 0 (S0 rsI)
sym_walk w20 := run code jumpTargets [] 20 (S0 rsB)
sym_walk w26 := run code jumpTargets [] 26 (S0 rsB)
sym_walk w34 := run code jumpTargets [36] 34 (S0 [])
sym_walk w36 := run code jumpTargets [] 36 (S0 rsO)

variable [Host] {rt : Runtime} {k S Sc N : Nat} {Y Z : Ctx} {A B : Abs} {m : MachineData} {R : BitVec 64} {lo hi a b c n : Nat} {Q : MachineState → Prop}

/-- **A call of `median3_rec`.** -/
theorem callM {F : Nat} (hq : MedAt rt Sc N) (hb : Body rt S F Z R m) (hS : Sc + F ≤ S) (hF : F % 16 = 0) (h8 : 8 ≤ Z.q) (h1 : Z.h2 = 0) {st : MachineState} (hR : Rel Z B m st.data) (hpc : st.pc = Kraken.label! medLabel)
    (hsp : B.r .rsp = Z.fb) (hg : B.M .g = (Kraken.label! "memcpy").toBitVec) (hn : n < N) (g : MArgs Z B lo hi a b c n)
    (cont : ∀ D st' r, Rel Z D m st'.data → st'.pc = retOf st.data → D.r .rsp = Z.fb + 8#64 → (∀ r, calleeSaved r = true → D.r r = B.r r) → lo ≤ r → r < hi → D.r .rax = Z.v + BitVec.ofNat 64 (8 * r) → (∀ i < Z.N, D.M (.v i) = B.M (.v i)) →
      (∀ l, Z.OkR l 1 → (∀ i, l ≠ .v i) → (∀ i, l ≠ .b i) → l ≠ .f 0 → D.M l = B.M l) → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  obtain ⟨C, h1', h2, h3, h4, h5, -, h6⟩ := hb.call hR hsp hg (Sc := Sc) hS hF none (by simp)
  have hN := g.hN
  refine hq _ C lo hi a b c n st Q h1' hn ⟨g.ha, g.hb, g.hc, g.hN, fun i i1 i2 ↦ by rw [h3 i (by omega)]; exact g.hP i i1 i2, (h2 _).trans g.rdi, (h2 _).trans g.rsi, (h2 _).trans g.rdx, (h2 _).trans g.rcx⟩ hpc fun A' st' r p r1 r2 r3 r4 ↦ ?_
  obtain ⟨q1, D, q2, q3, q4, q5, q6⟩ := h6 A' st' p
  refine cont D st' r q2 q1 (by rw [q3, p.rsp, h2, hsp]) (fun r hr ↦ by rw [q3, p.saved r hr, h2]) r1 r2 ((q3 _).trans r3) (fun i hi ↦ by rw [q4 i hi, r4 i hi, h3 i hi]) fun l hl n1 n2 n3 ↦ q6 l hl n1 n2 n3 (fun i hi he ↦ ?_) fun i hi he ↦ ?_
  · subst he; have := hl.2.1; omega
  · subst he; have h9 := hl.1; have h10 := hl.2; omega

/-- What the function's own context keeps. -/
structure Keep (Y : Ctx) (A B : Abs) (m : MachineData) : Prop where
  rsp : B.r .rsp = A.r .rsp - 56#64
  sv : B.M (.f 56) = A.r .rbp ∧ B.M (.f 48) = A.r .r15 ∧ B.M (.f 40) = A.r .r14 ∧ B.M (.f 32) = A.r .r13 ∧ B.M (.f 24) = A.r .r12 ∧ B.M (.f 16) = A.r .rbx ∧ Int64.ofBitVec (B.M (.f 64)) = retOf m
  g : B.M .g = (Kraken.label! "memcpy").toBitVec
  v : ∀ i < Y.N, B.M (.v i) = A.M (.v i)

set_option maxHeartbeats 2000000 in
/-- **The median of three words** (36 to the return). -/
theorem med_end (hp : Placed code k) {st0 : MachineState} (h : FnPre rt S Y A st0.data) (hb : Body rt S 64 (Y.frame (A.r .rsp) 64 0 0 72) (A.r .rsp) st0.data) (q : Keep Y A B st0.data) (hN : hi ≤ Y.N) (hP : ∀ i, lo ≤ i → i < hi → A.M (.v i) ∈ Y.P)
    (ha : lo ≤ a ∧ a < hi) (hb' : lo ≤ b ∧ b < hi) (hc : lo ≤ c ∧ c < hi) (rdi : B.r .rdi = Y.v + BitVec.ofNat 64 (8 * a)) (rbx : B.r .rbx = Y.v + BitVec.ofNat 64 (8 * b)) (r14 : B.r .r14 = Y.v + BitVec.ofNat 64 (8 * c))
    {st : MachineState} (hR : Rel (Y.frame (A.r .rsp) 64 0 0 72) B st0.data st.data) (hpc : st.pc = Host.addrOf (k + 36))
    (cont : ∀ A' st' r, FnPost Y A A' st0.data st' → lo ≤ r → r < hi → A'.r .rax = Y.v + BitVec.ofNat 64 (8 * r) → (∀ i < Y.N, A'.M (.v i) = A.M (.v i)) → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have hY := hb.base.ok
  have efb : (Y.frame (A.r .rsp) 64 0 0 72).fb = A.r .rsp - 64#64 := rfl
  have pa : B.M (.v a) ∈ Y.P := by rw [q.v a (by omega)]; exact hP a ha.1 ha.2
  have pb : B.M (.v b) ∈ Y.P := by rw [q.v b (by omega)]; exact hP b hb'.1 hb'.2
  have pc : B.M (.v c) ∈ Y.P := by rw [q.v c (by omega)]; exact hP c hc.1 hc.2
  refine go (ri := 0) (A := B.ret (k + 0)) (ls := [.f 0, .v a, .v b, .v c, .k (B.M (.v a)), .k (B.M (.v b)), .k (B.M (.v c))]) hp w36 (by decide +kernel) hY rfl (hR.ret _) hpc ?_ ?_ ?_ ?_
  · simp only [rsO, OkAll, Ctx.OkR, Loc.sz, Loc.wr, and_true, true_and]
    and_intros <;> first | exact pa | exact pb | exact pc | trivial | (show _ ≤ Y.N; omega) | (show 0 + 8 * 9 ≤ 64 + 8; decide) | (right; exact Nat.zero_le _) | (left; show 0 + 8 * 9 ≤ 72; decide) | decide
  · simp [rsO, ApAll, ApOne, Loc.Apart]
  · simp only [rsO, AlAll, AlOne, and_true]
    with_reducible and_intros
    all_goals cells [Abs.ret, oi_zero, Ctx.addr, efb, q.rsp, rdi, rbx, r14]
    all_goals first | with_reducible rfl | ((try rw [BitVec.add_comm 8#64]); adz)
  · refine ⟨fun st' hR2 _ hs2 ↦ ?_, trivial⟩
    generalize hC : Cells.next _ _ _ = C at hR2
    cells [Abs.ret, Nat.reduceMul] at hs2
    obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := q.sv
    have cM : ∀ l, C.M l = B.M l := fun l ↦ by rw [← hC]; states; cells [Abs.ret]
    obtain ⟨A', p1, p2, p3, -⟩ := h.ret (F := 64) (h1 := 0) (h2 := 0) (q := 72) hR2 (hs2.trans s7) (by rw [← hC]; states; cells [Abs.ret, q.rsp]; rw [BitVec.add_comm 8#64]; adi) fun r hr ↦ by
      cases r <;> first | cases hr | skip
      all_goals rw [← hC]; states; cells [Abs.ret, Nat.reduceMul]
      all_goals assumption
    have rx : C.r .rax = Y.v + BitVec.ofNat 64 (8 * a) ∨ C.r .rax = Y.v + BitVec.ofNat 64 (8 * b) ∨ C.r .rax = Y.v + BitVec.ofNat 64 (8 * c) := by
      rw [← hC]; states; cells [Abs.ret, rdi, rbx, r14]
      repeat' split
      all_goals first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl)
    have av : ∀ i < Y.N, A'.M (.v i) = A.M (.v i) := fun i hi ↦ (p2 i hi).trans ((cM _).trans (q.v i hi))
    rcases rx with rx | rx | rx
    · exact cont A' st' a p1 ha.1 ha.2 ((p3 _).trans rx) av
    · exact cont A' st' b p1 hb'.1 hb'.2 ((p3 _).trans rx) av
    · exact cont A' st' c p1 hc.1 hc.2 ((p3 _).trans rx) av


set_option maxHeartbeats 4000000 in
/-- **`median3_rec`**, given its calls of itself. -/
theorem med_step (hp : Placed code k) (hS : 64 ≤ S) (hq : 8 ≤ n → Sc + 64 ≤ S ∧ n / 8 < N ∧ MedAt rt Sc N) (hn : n < 2 ^ 32) {st : MachineState} (h : FnPre rt S Y A st.data) (g : MArgs Y A lo hi a b c n) (hpc : st.pc = Kraken.label! medLabel)
    (cont : ∀ A' st' r, FnPost Y A A' st.data st' → lo ≤ r → r < hi → A'.r .rax = Y.v + BitVec.ofNat 64 (8 * r) → (∀ i < Y.N, A'.M (.v i) = A.M (.v i)) → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have hl : Kraken.label! medLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  obtain ⟨ha, hb1, hc, hN, hP, rdi, rsi, rdx, rcx⟩ := g
  obtain ⟨hb, B, hR, br, bv, bb, bk, bg, -, bret⟩ := h.body (F := 64) (h1 := 0) (h2 := 0) (q := 72) hS (by decide) (by decide)
  have hY := hb.base.ok
  have hvs := hY.vs
  have efb : (Y.frame (A.r .rsp) 64 0 0 72).fb = A.r .rsp - 64#64 := rfl
  have ok0 : (Y.frame (A.r .rsp) 64 0 0 72).OkR (.f 0) 9 := ⟨rfl, by show 0 + 8 * 9 ≤ 64 + 8; decide, .inr (Nat.zero_le _), .inl (by show 0 + 8 * 9 ≤ 72; decide)⟩
  have okf : ∀ o, o % 8 = 0 → o ≤ 64 → (Y.frame (A.r .rsp) 64 0 0 72).OkR (.f o) 1 := fun o h1 h2 ↦ ⟨h1, by show o + 8 * 1 ≤ 64 + 8; omega, .inr (Nat.zero_le _), .inl (by show o + 8 * 1 ≤ 72; omega)⟩
  refine go (ri := 20) (A := B.ret (k + 20)) (ls := [.f 0]) hp w0 (by decide +kernel) hY rfl (hR.ret _) (hpc.trans hl) ⟨⟨rfl, by decide, .inr rfl⟩, ok0, trivial⟩ (by simp [rsI, ApAll, ApOne]) ?_ ?_
  · simp only [rsI, AlAll, AlOne, and_true]
    with_reducible and_intros
    all_goals cells [Abs.ret, oi_zero, Ctx.addr, efb, br]
    all_goals adz
  have keep : ∀ C : Abs, C.r .rsp = A.r .rsp - 56#64 ∨ C.r .rsp = A.r .rsp - 64#64 → (∀ l, (∀ o < 64, l ≠ .f o) → C.M l = B.M l) → C.M (.f 56) = A.r .rbp ∧ C.M (.f 48) = A.r .r15 ∧ C.M (.f 40) = A.r .r14 ∧ C.M (.f 32) = A.r .r13 ∧ C.M (.f 24) = A.r .r12 ∧ C.M (.f 16) = A.r .rbx →
      ∀ D : Abs, D.r .rsp = A.r .rsp - 56#64 → (∀ l, (Y.frame (A.r .rsp) 64 0 0 72).OkR l 1 → (∀ i, l ≠ .b i) → l ≠ .f 0 → D.M l = C.M l) → Keep Y A D st.data := by
    intro C _ h2 h3 D h4 h5
    have w : ∀ o, o % 8 = 0 → 0 < o → o ≤ 64 → D.M (.f o) = C.M (.f o) := fun o h1 h6 h7 ↦ h5 _ (okf o h1 h7) (by simp) (by simp only [ne_eq, Loc.f.injEq]; omega)
    refine ⟨h4, ⟨(w 56 rfl (by decide) (by decide)).trans h3.1, (w 48 rfl (by decide) (by decide)).trans h3.2.1, (w 40 rfl (by decide) (by decide)).trans h3.2.2.1, (w 32 rfl (by decide) (by decide)).trans h3.2.2.2.1, (w 24 rfl (by decide) (by decide)).trans h3.2.2.2.2.1,
      (w 16 rfl (by decide) (by decide)).trans h3.2.2.2.2.2, ?_⟩, (h5 .g rfl (by simp) (by simp)).trans ((h2 _ (by simp)).trans (bg.trans h.got)), fun i hi ↦ (h5 (.v i) hi (by simp) (by simp)).trans ((h2 _ (by simp)).trans (bv i hi))⟩
    rw [w 64 rfl (by decide) (by decide), h2 _ (by simp only [ne_eq, Loc.f.injEq]; omega)]; exact bret
  refine ⟨fun st1 hR1 hc1 hs1 ↦ ?_, fun st1 hR1 hc1 hs1 ↦ ?_, trivial⟩
  all_goals
    cells [Abs.ret, br, rcx, BitVec.toNat_ofNat] at hc1
    generalize hC : Cells.next _ _ _ = C at hR1
    have cM : ∀ l, (∀ o < 64, l ≠ .f o) → C.M l = B.M l := fun l h1 ↦ by rw [← hC]; states; cells [Abs.ret, Nat.reduceMul, Nat.reduceLT, h1]
    have cs : C.M (.f 56) = A.r .rbp ∧ C.M (.f 48) = A.r .r15 ∧ C.M (.f 40) = A.r .r14 ∧ C.M (.f 32) = A.r .r13 ∧ C.M (.f 24) = A.r .r12 ∧ C.M (.f 16) = A.r .rbx := by rw [← hC]; states; cells [Abs.ret, br, Nat.reduceMul, Nat.reduceEqDiff, and_self]
  · have c1 : C.r .rsp = A.r .rsp - 56#64 := by rw [← hC]; states; cells [Abs.ret, br]; adi
    exact med_end hp h hb (keep C (.inl c1) cM cs C c1 fun _ _ _ _ ↦ rfl) hN hP ⟨ha.1, ha.2.2⟩ ⟨hb1.1, hb1.2.2⟩ ⟨hc.1, hc.2.2⟩ (by rw [← hC]; states; cells [Abs.ret, br, rdi]) (by rw [← hC]; states; cells [Abs.ret, br, rsi]) (by rw [← hC]; states; cells [Abs.ret, br, rdx]) hR1 hs1 cont
  · have n8 : 8 ≤ n := by omega
    obtain ⟨q1, q2, q3⟩ := hq n8
    obtain ⟨L, eL⟩ : ∃ L, n / 8 = L := ⟨_, rfl⟩
    have sL : bop .shr .W64 (BitVec.ofNat 64 n) 3#64 = BitVec.ofNat 64 L := (shr_nat (j := 3) (by omega) (by decide)).trans (congrArg _ eL)
    have s5 : ∀ x : BitVec 64, bop .shl .W64 x 5#64 = x * 32#64 := fun x ↦ shl_mul x (j := 5) (by decide)
    have L8 : 8 * L ≤ n := by omega
    have c1 : C.r .rsp = A.r .rsp - 64#64 := by rw [← hC]; states; cells [Abs.ret, br]; adi
    have c2 : C.r .rbx = Y.v + BitVec.ofNat 64 (8 * b) := by rw [← hC]; states; cells [Abs.ret, br, rsi]
    have c3 : C.r .r14 = Y.v + BitVec.ofNat 64 (8 * c) := by rw [← hC]; states; cells [Abs.ret, br, rdx]
    have c4 : C.r .r13 = BitVec.ofNat 64 L := by rw [← hC]; states; cells [Abs.ret, br, rcx, sL]
    have c5 : C.r .r15 = BitVec.ofNat 64 (32 * L) := by rw [← hC]; states; cells [Abs.ret, br, rcx, sL, s5]; adr
    have c6 : C.r .r12 = BitVec.ofNat 64 (56 * L) := by rw [← hC]; states; cells [Abs.ret, br, rcx, sL]; adr
    have cP : ∀ C : Abs, (∀ i < Y.N, C.M (.v i) = A.M (.v i)) → ∀ i, lo ≤ i → i < hi → C.M (.v i) ∈ Y.P := fun C h i h1 h2 ↦ by rw [h i (by omega)]; exact hP i h1 h2
    have cv : ∀ i < Y.N, C.M (.v i) = A.M (.v i) := fun i hi ↦ (cM _ (by simp)).trans (bv i hi)
    refine callM (Z := Y.frame (A.r .rsp) 64 0 0 72) (lo := lo) (hi := hi) (a := a) (b := a + 4 * L) (c := a + 7 * L) (n := L) q3 hb q1 (by decide) (by show 8 ≤ 72; decide) rfl hR1 hs1.1 (by rw [c1, efb]) ((cM _ (by simp)).trans (bg.trans h.got)) (by omega)
      ⟨by omega, by omega, by omega, hN, cP C cv, by rw [← hC]; states; cells [Abs.ret, br, rdi]; try rfl, by rw [← hC]; states; cells [Abs.ret, br, rdi, rcx, sL, s5]; show Y.v + _ + _ = Y.v + _; adi, by rw [← hC]; states; cells [Abs.ret, br, rdi, rcx, sL]; show Y.v + _ + _ = Y.v + _; adi, by rw [← hC]; states; cells [Abs.ret, br, rcx, sL]⟩
      fun D st2 r1 hR2 hpc2 d1 d2 r1a r1b d3 d4 d5 ↦ ?_
    have hsub : A.r .rsp - 64#64 + 8#64 = A.r .rsp - 56#64 := by adi
    have dK : Keep Y A D st.data := keep C (.inr c1) cM cs D (d1.trans (by rw [efb]; exact hsub)) fun l hl n1 n2 ↦ by
      by_cases hv : ∃ i, l = .v i
      · obtain ⟨i, rfl⟩ := hv; exact d4 i hl
      · exact d5 l hl (fun i e ↦ hv ⟨i, e⟩) n1 n2
    have al1 : ∀ X : Abs, X.r .rsp = A.r .rsp - 56#64 → AlAll (Y.frame (A.r .rsp) 64 0 0 72) (X.ret (k + 26)) [.f 0] [.f 0] rsB := fun X hX ↦ by
      simp only [rsB, AlAll, AlOne, and_true]; cells [Abs.ret, Ctx.addr, hX, efb]; exact ⟨by adi, by adi⟩
    refine go (ri := 26) (A := D.ret (k + 26)) (ls := [.f 0]) hp w20 (by decide +kernel) hY rfl (hR2.ret _) (hpc2.trans hs1.2) ⟨⟨rfl, by decide, .inr rfl⟩, ok0, trivial⟩ (by simp [rsB, ApAll, ApOne]) (al1 D dK.rsp) ?_
    refine ⟨fun st3 hR3 _ hs3 ↦ ?_, trivial⟩
    generalize hG : Cells.next _ _ _ = G at hR3
    have gM : ∀ l, l ≠ .f 0 → G.M l = D.M l := fun l h1 ↦ by rw [← hG]; states; cells [Abs.ret, h1]
    have e2 := (d2 .rbx rfl).trans c2; have e3 := (d2 .r14 rfl).trans c3; have e4 := (d2 .r13 rfl).trans c4; have e5 := (d2 .r15 rfl).trans c5; have e6 := (d2 .r12 rfl).trans c6
    have gv : ∀ i < Y.N, G.M (.v i) = A.M (.v i) := fun i hi ↦ (gM _ (by simp)).trans (dK.v i hi)
    have gsp : G.r .rsp = A.r .rsp - 64#64 := by rw [← hG]; states; cells [Abs.ret, dK.rsp]; adi
    refine callM (Z := Y.frame (A.r .rsp) 64 0 0 72) (lo := lo) (hi := hi) (a := b) (b := b + 4 * L) (c := b + 7 * L) (n := L) q3 hb q1 (by decide) (by show 8 ≤ 72; decide) rfl hR3 hs3.1 (by rw [gsp, efb]) ((gM _ (by simp)).trans dK.g) (by omega)
      ⟨by omega, by omega, by omega, hN, cP G gv, by rw [← hG]; states; cells [Abs.ret, e2]; try rfl, by rw [← hG]; states; cells [Abs.ret, e2, e5]; show Y.v + _ + _ = Y.v + _; adi, by rw [← hG]; states; cells [Abs.ret, e2, e6]; show Y.v + _ + _ = Y.v + _; adi, by rw [← hG]; states; cells [Abs.ret, e4]⟩
      fun H st4 r2 hR4 hpc4 f1 f2 r2a r2b f3 f4 f5 ↦ ?_
    have hK : Keep Y A H st.data := keep C (.inr c1) cM cs H (f1.trans (by rw [efb]; exact hsub)) fun l hl n1 n2 ↦ by
      by_cases hv : ∃ i, l = .v i
      · obtain ⟨i, rfl⟩ := hv; exact (f4 i hl).trans ((gM _ n2).trans (d4 i hl))
      · exact (f5 l hl (fun i e ↦ hv ⟨i, e⟩) n1 n2).trans ((gM _ n2).trans (d5 l hl (fun i e ↦ hv ⟨i, e⟩) n1 n2))
    have g3 := (f2 .r14 rfl).trans (show G.r .r14 = Y.v + BitVec.ofNat 64 (8 * c) by rw [← hG]; states; cells [Abs.ret, e3])
    have g4 := (f2 .r13 rfl).trans (show G.r .r13 = BitVec.ofNat 64 L by rw [← hG]; states; cells [Abs.ret, e4])
    have g5 := (f2 .r15 rfl).trans (show G.r .r15 = BitVec.ofNat 64 (32 * L) by rw [← hG]; states; cells [Abs.ret, e5])
    have g6 := (f2 .r12 rfl).trans (show G.r .r12 = BitVec.ofNat 64 (56 * L) by rw [← hG]; states; cells [Abs.ret, e6])
    have g7 := (f2 .rbp rfl).trans (show G.r .rbp = Y.v + BitVec.ofNat 64 (8 * r1) by rw [← hG]; states; cells [Abs.ret, d3]; rfl)
    refine go (ri := 34) (A := H.ret (k + 34)) (ls := [.f 0]) hp w26 (by decide +kernel) hY rfl (hR4.ret _) (hpc4.trans hs3.2) ⟨⟨rfl, by decide, .inr rfl⟩, ok0, trivial⟩ (by simp [rsB, ApAll, ApOne]) (al1 H hK.rsp) ?_
    refine ⟨fun st5 hR5 _ hs5 ↦ ?_, trivial⟩
    generalize hJ : Cells.next _ _ _ = J at hR5
    have jM : ∀ l, l ≠ .f 0 → J.M l = H.M l := fun l h1 ↦ by rw [← hJ]; states; cells [Abs.ret, h1]
    have jv : ∀ i < Y.N, J.M (.v i) = A.M (.v i) := fun i hi ↦ (jM _ (by simp)).trans (hK.v i hi)
    have jsp : J.r .rsp = A.r .rsp - 64#64 := by rw [← hJ]; states; cells [Abs.ret, hK.rsp]; adi
    refine callM (Z := Y.frame (A.r .rsp) 64 0 0 72) (lo := lo) (hi := hi) (a := c) (b := c + 4 * L) (c := c + 7 * L) (n := L) q3 hb q1 (by decide) (by show 8 ≤ 72; decide) rfl hR5 hs5.1 (by rw [jsp, efb]) ((jM _ (by simp)).trans hK.g) (by omega)
      ⟨by omega, by omega, by omega, hN, cP J jv, by rw [← hJ]; states; cells [Abs.ret, g3]; try rfl, by rw [← hJ]; states; cells [Abs.ret, g3, g5]; show Y.v + _ + _ = Y.v + _; adi, by rw [← hJ]; states; cells [Abs.ret, g3, g6]; show Y.v + _ + _ = Y.v + _; adi, by rw [← hJ]; states; cells [Abs.ret, g4]⟩
      fun U st6 r3 hR6 hpc6 u1 u2 r3a r3b u3 u4 u5 ↦ ?_
    have uK : Keep Y A U st.data := keep C (.inr c1) cM cs U (u1.trans (by rw [efb]; exact hsub)) fun l hl n1 n2 ↦ by
      by_cases hv : ∃ i, l = .v i
      · obtain ⟨i, rfl⟩ := hv; exact (u4 i hl).trans ((jM _ n2).trans ((f4 i hl).trans ((gM _ n2).trans (d4 i hl))))
      · have nv := fun i e ↦ hv ⟨i, e⟩
        exact (u5 l hl nv n1 n2).trans ((jM _ n2).trans ((f5 l hl nv n1 n2).trans ((gM _ n2).trans (d5 l hl nv n1 n2))))
    have v7 := (u2 .rbp rfl).trans (show J.r .rbp = Y.v + BitVec.ofNat 64 (8 * r1) by rw [← hJ]; states; cells [Abs.ret, g7])
    have v8 := (u2 .rbx rfl).trans (show J.r .rbx = Y.v + BitVec.ofNat 64 (8 * r2) by rw [← hJ]; states; cells [Abs.ret, f3]; rfl)
    refine go (ri := 0) (A := U.ret (k + 0)) (ls := []) hp w34 (by decide +kernel) hY rfl (hR6.ret _) (hpc6.trans hs5.2) trivial trivial trivial ?_
    refine ⟨fun st7 hR7 _ hs7 ↦ ?_, trivial⟩
    generalize hW : Cells.next _ _ _ = W at hR7
    have wM : ∀ l, W.M l = U.M l := fun l ↦ by rw [← hW]; states; cells [Abs.ret]
    have wK : Keep Y A W st.data := ⟨by rw [← hW]; states; cells [Abs.ret, uK.rsp], by simp only [wM]; exact uK.sv, (wM _).trans uK.g, fun i hi ↦ (wM _).trans (uK.v i hi)⟩
    exact med_end hp h hb wK hN hP ⟨r1a, r1b⟩ ⟨r2a, r2b⟩ ⟨r3a, r3b⟩ (by rw [← hW]; states; cells [Abs.ret, v7]; try rfl) (by rw [← hW]; states; cells [Abs.ret, v8]; try rfl) (by rw [← hW]; states; cells [Abs.ret, u3]; try rfl) hR7 hs7 cont

/-- **`median3_rec`** for fewer than `8 ^ (d + 1)` words, with `64` bytes of stack a level. -/
theorem med_fn (hp : Placed code k) : ∀ (d S : Nat), 64 * (d + 1) ≤ S → 8 ^ (d + 1) ≤ 2 ^ 32 → MedAt rt S (8 ^ (d + 1)) := by
  intro d
  induction d with
  | zero => exact fun S hS _ Y A lo hi a b c n st Q h hn g hpc cont ↦ med_step (Sc := 0) (N := 0) hp (by omega) (fun h8 ↦ by omega) (by omega) h g hpc cont
  | succ d ih =>
    intro S hS hd Y A lo hi a b c n st Q h hn g hpc cont
    have e : 8 ^ (d + 1 + 1) = 8 * 8 ^ (d + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    exact med_step (Sc := 64 * (d + 1)) (N := 8 ^ (d + 1)) hp (by omega) (fun _ ↦ ⟨by omega, by omega, ih _ (Nat.le_refl _) (by omega)⟩) (by omega) h g hpc cont

end

#guard_axioms med_fn

end ProverAsm.Bus.X64.Sort.Med3B
