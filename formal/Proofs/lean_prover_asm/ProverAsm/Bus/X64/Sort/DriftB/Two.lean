module

public import ProverAsm.Bus.X64.Sort.DriftB.State
public import ProverAsm.Bus.X64.Sort.Cells.Shift
public meta import ProverAsm.Bus.X64.Sort.Cells.Ev
public meta import ProverAsm.Bus.X64.Sort.DriftB.Walks
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafLeafBlockClosure04
import ProverAsm.Heavy

/-!
# `drift::sort<&LeafBlock>`: the two topmost runs

`Two`: at the merge of two runs of `a` and `b` words that end at word `q`. `two_merge`: from directive 337, both sorted, to one sorted run (255, then 261 or 408). `two_sort`: an unsorted one is sorted first by `quicksort`. `merge_loop`: from 261 to the push (408).
-/

namespace ProverAsm.Bus.X64.Sort.DriftB

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Bus.X64.Sort.Cells ProverAsm.Bus.X64.Sort.SmallB
open ProverX64V3Clmul.Bus.LeafLeafBlockClosure04

@[expose] public section

/-- The frame's words in the merge loop: the next run, of code `nc`, begins at word `q`. -/
structure Hd (Z : Ctx) (A : Abs) (lo n q nc : Nat) : Prop where
  m8 : A.M (.f 8) = Z.v + BitVec.ofNat 64 (8 * (lo + q))
  m48 : A.M (.f 48) = BitVec.ofNat 64 nc
  m88 : q = n → A.M (.f 88) = 0#64
  m120 : A.M (.f 120) = Z.v + BitVec.ofNat 64 (8 * (lo + q - 1))
  m128 : A.M (.f 128) = BitVec.ofNat 64 q

/-- What the two loops share: the next run, where it begins. -/
structure Nxt (Z : Ctx) (K : BitVec 64 → BitVec 64) (E : Bool) (A : Abs) (lo n q nc : Nat) : Prop where
  qn : q ≤ n
  nx : q < n → NxOk K E A lo n q nc

/-- **At the merge loop** (261): `s` runs on the stack, the run `c` before word `q`. -/
structure MS [Kraken.Labels] (Z : Ctx) (K : BitVec 64 → BitVec 64) (E : Bool) (A0 A : Abs) (lo n g s q c nc : Nat) : Prop extends DB Z K A0 A lo n g, Hd Z A lo n q nc, Nxt Z K E A lo n q nc, Cur K E A lo n s q c where
  s2 : 2 ≤ s
  rbx : A.r .rbx = Z.b
  r11 : A.r .r11 = BitVec.ofNat 64 Z.NB
  r14 : A.r .r14 = BitVec.ofNat 64 c
  r9 : A.r .r9 = BitVec.ofNat 64 s
  r8 : A.r .r8 = BitVec.ofNat 64 nc
  r13 : A.r .r13 = BitVec.ofNat 64 q
  rdx : q = n → A.r .rdx = 0#64

/-- **At the push** (408). -/
structure PS [Kraken.Labels] (Z : Ctx) (K : BitVec 64 → BitVec 64) (E : Bool) (A0 A : Abs) (lo n g s q c nc : Nat) : Prop extends DB Z K A0 A lo n g, Nxt Z K E A lo n q nc, Cur K E A lo n s q c where
  sn : q = n → s = 1
  rbx : A.r .rbx = Z.b
  r11 : A.r .r11 = BitVec.ofNat 64 Z.NB
  r14 : A.r .r14 = BitVec.ofNat 64 c
  r9 : A.r .r9 = BitVec.ofNat 64 s
  r8 : A.r .r8 = BitVec.ofNat 64 nc
  r13 : A.r .r13 = BitVec.ofNat 64 q

/-- **Two runs** of `a` and `b` words that end at word `q`, the left one sorted if `sl`, the right one if `sr`; `s` runs below them. -/
structure Two [Kraken.Labels] (Z : Ctx) (K : BitVec 64 → BitVec 64) (E : Bool) (A0 A : Abs) (lo n g s q a b nc : Nat) (sl sr : Prop) : Prop extends DB Z K A0 A lo n g, Hd Z A lo n q nc, Nxt Z K E A lo n q nc where
  s1 : 1 ≤ s
  a11 : 11 ≤ a
  b1 : 1 ≤ b
  ab : a + b ≤ q
  st : RunsF K E A lo s (q - (a + b))
  hl : sl → Srt K (seg A.M .v (lo + (q - (a + b))) a)
  hr : sr → Srt K (seg A.M .v (lo + (q - b)) b)
  m64 : A.M (.f 64) = BitVec.ofNat 64 s
  rbx : A.r .rbx = Z.b
  r12 : A.r .r12 = BitVec.ofNat 64 a
  rbp : A.r .rbp = BitVec.ofNat 64 b
  r13 : A.r .r13 = Z.v + BitVec.ofNat 64 (8 * (lo + (q - (a + b))))
  r15 : A.r .r15 = BitVec.ofNat 64 (a + b)

end

public section

sym_walk w261 := run code jumpTargets [261, 408, 293, 317] 261 (S0 rsT)
sym_walk w293 := run code jumpTargets [337, 255] 293 (S0 rsL)
sym_walk w312 := run code jumpTargets [293, 317] 312 (S0 rsL)
sym_walk w317 := run code jumpTargets [] 317 (S0 rsL)
sym_walk w331 := run code jumpTargets [337, 255] 331 (S0 rsL)
sym_walk w255 := run code jumpTargets [261, 408] 255 (S0 rsL)

variable [Host] {rt : Runtime} {k S Sc : Nat} {Z : Ctx} {K : BitVec 64 → BitVec 64} {E : Bool} {A0 A B D : Abs} {m : MachineData} {R : BitVec 64} {lo n g s q a b c nc : Nat} {sl sr sl' sr' : Prop} {Q : MachineState → Prop}

omit [Host] in
theorem rsL_ok (hF : DFrame Z) : OkAll Z [.f 0, .f4 76, .f 80] rsL := by
  simp only [rsL, OkAll, Ctx.OkR, Loc.sz, Loc.wr, hF.F, hF.h1, hF.h2, hF.q]; simp
omit [Host] in
theorem rsL_ap : ApAll [.f 0, .f4 76, .f 80] rsL := by simp [rsL, ApAll, ApOne, Loc.Apart]
omit [Host] in
theorem rsL_al [Kraken.Labels] {ls : List Loc} (hsp : A.r .rsp = Z.fb + 8#64) : AlAll Z A ls [.f 0, .f4 76, .f 80] rsL := by
  simp only [rsL, AlAll, AlOne, and_true]
  with_reducible and_intros
  all_goals cells [Ctx.addr, hsp]
  all_goals adi

omit [Host] in
/-- The words of the run stack are cells. -/
theorem stk_ok (hF : DFrame Z) {i : Nat} (hi : i < 66) : Z.OkR (.f (208 + 8 * i)) 1 := by simp only [Ctx.OkR, hF.F, hF.h1, hF.h2, hF.q]; omega
omit [Host] in
theorem w_ok (hF : DFrame Z) {o : Nat} (h8 : o % 8 = 0) (hi : o ≤ 64 ∨ 80 ≤ o ∧ o ≤ 128 ∨ 208 ≤ o ∧ o ≤ 784) : Z.OkR (.f o) 1 := by simp only [Ctx.OkR, hF.F, hF.h1, hF.h2, hF.q]; omega

omit [Host] in
theorem Hd.of (h : Hd Z A lo n q nc) (hw : ∀ o ∈ [8, 48, 88, 120, 128], B.M (.f o) = A.M (.f o)) : Hd Z B lo n q nc :=
  ⟨(hw 8 (by decide)).trans h.m8, (hw 48 (by decide)).trans h.m48, fun e ↦ (hw 88 (by decide)).trans (h.m88 e), (hw 120 (by decide)).trans h.m120, (hw 128 (by decide)).trans h.m128⟩

omit [Host] in
theorem Nxt.of (h : Nxt Z K E A lo n q nc) (hv : ∀ i, lo + q ≤ i → i < lo + n → B.M (.v i) = A.M (.v i)) : Nxt Z K E B lo n q nc :=
  ⟨h.qn, fun e ↦ by obtain ⟨h1, h2, h3, h4⟩ := h.nx e; exact ⟨h1.congr fun i h5 h6 ↦ hv i h5 (by omega), h2, h3, h4⟩⟩

omit [Host] in
/-- **One of two runs comes sorted**, or nothing of the slice changes. -/
theorem Two.step [Kraken.Labels] (t : Two Z K E A0 A lo n g s q a b nc sl sr) (hF : DFrame Z) (hN : lo + n ≤ Z.N) (hn : n ≤ 256) (hl : ∀ l, Z.OkR l 1 → (∀ i, l ≠ .v i) → (∀ i, l ≠ .b i) → l ≠ .f 0 → B.M l = A.M l) (hr : ∀ r ∈ [Reg64.rbx, .r12, .rbp, .r13, .r15], B.r r = A.r r) (hsp : B.r .rsp = Z.fb + 8#64)
    (hv : VIn Z.N K A0 B lo n) (ho : ∀ i < Z.N, i < lo + (q - (a + b)) ∨ lo + q ≤ i → B.M (.v i) = A.M (.v i)) (h1 : sl' → Srt K (seg B.M .v (lo + (q - (a + b))) a)) (h2 : sr' → Srt K (seg B.M .v (lo + (q - b)) b)) : Two Z K E A0 B lo n g s q a b nc sl' sr' := by
  have qn := t.qn
  have ab := t.ab
  have sb := t.st.le
  exact { t.toDB.step (fun l h3 h4 h5 h6 ↦ hl l h6 (fun i e ↦ by subst e; cases h3) (fun i e ↦ by subst e; cases h3) (fun e ↦ by subst e; cases h3)) hF hsp hv,
    t.toHd.of (fun o ho' ↦ hl _ (by simp only [List.mem_cons, List.not_mem_nil, or_false] at ho'; exact w_ok hF (by omega) (by omega)) (by simp) (by simp) (by simp only [ne_eq, Loc.f.injEq]; rintro rfl; revert ho'; decide)),
    t.toNxt.of (fun i h3 h4 ↦ ho i (by omega) (.inr h3)) with
    s1 := t.s1, a11 := t.a11, b1 := t.b1, ab := t.ab
    st := t.st.congr (fun i hi ↦ hl _ (stk_ok hF (by omega)) (by simp) (by simp) (by simp only [ne_eq, Loc.f.injEq]; omega)) fun i h3 h4 ↦ ho i (by omega) (.inl h4)
    hl := h1, hr := h2
    m64 := (hl _ (w_ok hF rfl (by decide)) (by simp) (by simp) (by simp)).trans t.m64
    rbx := (hr _ (by simp)).trans t.rbx, r12 := (hr _ (by simp)).trans t.r12, rbp := (hr _ (by simp)).trans t.rbp, r13 := (hr _ (by simp)).trans t.r13, r15 := (hr _ (by simp)).trans t.r15 }

/-- The state with RSP as before the call's push. -/
@[expose] def upR (A : Abs) (x : BitVec 64) : Abs := { A with r := fun r ↦ if r = .rsp then x else A.r r }

/-- The facts about the code and the memory that every step uses. -/
structure Env0 [Host] (rt : Runtime) (k S Sc : Nat) (Z : Ctx) (R : BitVec 64) (m : MachineData) (E : Bool) (lo n g : Nat) : Prop where
  hp : Placed code k
  hb : Body rt S 784 Z R m
  hF : DFrame Z
  hcp : MemcpySpec rt Sc
  hS : Sc + 784 ≤ S
  hqs : E = false → QsAt rt Sc 256 16
  hqe : QsAt rt Sc 32 0
  hN : lo + n ≤ Z.N
  hn : n ≤ 256
  hNB : n + 16 ≤ Z.NB
  n21 : 21 ≤ n
  g11 : 11 ≤ g
  g64 : g ≤ 64
  hP : ∀ i < n, True

set_option maxHeartbeats 2000000 in
/-- **The merge of two sorted runs** (337 to 255, then to the loop's head or to the push). -/
theorem two_merge (e : Env0 rt k S Sc Z R m E lo n g) (hP : ∀ i < n, A0.M (.v (lo + i)) ∈ Z.P) (t : Two Z K E A0 A lo n g s q a b nc True True) (h11 : A.r .r11 = BitVec.ofNat 64 Z.NB) {st : MachineState} (hR : Rel Z A m st.data) (hpc : st.pc = Host.addrOf (k + 337))
    (c1 : ∀ B st' c, 2 ≤ s → MS Z K E A0 B lo n g s q c nc → Rel Z B m st'.data → st'.pc = Host.addrOf (k + 261) → Eventually (step1 Host.exe) Q st')
    (c2 : ∀ B st' c, PS Z K E A0 B lo n g 1 q c nc → Rel Z B m st'.data → st'.pc = Host.addrOf (k + 408) → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have qn := t.qn; have ab := t.ab; have a11 := t.a11; have b1 := t.b1; have s1 := t.s1; have hN := e.hN; have hNB := e.hNB; have hn := e.hn
  have hF := e.hF
  have sb := t.st.le
  have hvs := e.hb.base.ok.vs
  generalize hp0 : q - (a + b) = p0 at *
  have e1 : lo + p0 + a = lo + (q - b) := by omega
  have e2 : lo + p0 + a + b = lo + q := by omega
  have hPA : ∀ i < n, A.M (.v (lo + i)) ∈ Z.P := fun i hi ↦ by
    obtain ⟨j, hj, e⟩ := List.mem_map.mp (t.perm.subset (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))
    rw [← e]; exact hP j (List.mem_range.mp hj)
  have st0 := t.st
  refine merge_step e.hp e.hb hF e.hcp e.hS (K := K) (lo := lo + p0) (a := a) (c := b) (by omega) (by omega) (by omega) (by omega) t.rsp t.r12 t.rbp h11 (hp0 ▸ t.r13) t.f56 (by rw [e2]; exact t.m8) (by rw [e2]; exact t.m120) t.hg t.k
    (fun i hi ↦ by rw [Nat.add_assoc]; exact hPA _ (by omega)) (t.sub p0 (a + b) (by omega)) (hp0 ▸ t.hl trivial) (by rw [e1]; exact t.hr trivial) hR hpc fun C st1 hR1 hpc1 s1 s2 kp r1 r2 r3 r4 r5 r6 r7 r8 ↦ ?_
  have kv : ∀ i < Z.N, i < lo + p0 ∨ lo + p0 + (a + b) ≤ i → C.M (.v i) = A.M (.v i) := fun i hi h ↦ kp _ hi (by simp) (fun j hj ↦ by simp only [ne_eq, Loc.v.injEq]; omega) (by simp)
  have kw : ∀ o, o % 8 = 0 → o ≠ 0 → (o ≤ 64 ∨ 80 ≤ o ∧ o ≤ 128 ∨ 208 ≤ o ∧ o ≤ 784) → C.M (.f o) = A.M (.f o) := fun o h1 h2 h3 ↦ kp _ (w_ok hF h1 h3) (by simp) (by simp) (by simp only [ne_eq, Loc.f.injEq]; exact h2)
  have hv : VIn Z.N K A0 C lo n := t.toVIn.step (p := lo + p0) (l := a + b) (by omega) (by omega) hN s1.stb s2 kv
  have hdb : DB Z K A0 C lo n g := t.toDB.step (fun l h3 h4 h5 h6 ↦ kp l h6 (fun i e ↦ by subst e; cases h3) (fun i _ e ↦ by subst e; cases h3) (fun e ↦ by subst e; cases h3)) hF r1 hv
  have hhd : Hd Z C lo n q nc := t.toHd.of fun o ho ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; exact kw o (by omega) (by omega) (by omega)
  have hst : RunsF K E C lo s p0 := (hp0 ▸ t.st).congr (fun i hi ↦ kw _ (by omega) (by omega) (by omega)) fun i h3 h4 ↦ kv i (by omega) (.inl h4)
  have hnx : Nxt Z K E C lo n q nc := t.toNxt.of fun i h3 h4 ↦ kv i (by omega) (.inr (by omega))
  refine go (ri := 0) (A := C.ret (k + 0)) (ls := [.f 0, .f4 76, .f 80]) e.hp w255 (by decide +kernel) e.hb.base.ok rfl (hR1.ret _) hpc1 (rsL_ok hF) rsL_ap (rsL_al (A := C.ret (k + 0)) r1) ?_
  refine ⟨?_, ?_, trivial⟩
  all_goals
    intro st' hR2 hc2 hs2
    have r9 : C.r .r9 = BitVec.ofNat 64 s := by rw [r6, kw 64 rfl (by decide) (by decide)]; exact t.m64
    cells [Abs.ret, r9, BitVec.toNat_ofNat] at hc2
    generalize hB : Cells.next _ _ _ = B at hR2
    have bM : ∀ l, B.M l = C.M l := fun l ↦ by rw [← hB]; states; cells [Abs.ret]
    have hdb' : DB Z K A0 B lo n g := hdb.step (fun l _ _ _ _ ↦ bM l) hF (by rw [← hB]; states; cells [Abs.ret, r1]) (hv.same hN fun i _ ↦ bM _)
    have hhd' : Hd Z B lo n q nc := hhd.of fun o _ ↦ bM _
    have hnx' : Nxt Z K E B lo n q nc := hnx.of fun i _ _ ↦ bM _
    have bbx : B.r .rbx = Z.b := by rw [← hB]; states; cells [Abs.ret, hdb.f56]
    have b11 : B.r .r11 = BitVec.ofNat 64 Z.NB := by rw [← hB]; states; cells [Abs.ret, r5, hdb.f32]
    have b14 : B.r .r14 = BitVec.ofNat 64 (2 * (a + b) + 1) := by rw [← hB]; states; cells [Abs.ret, r3, t.r15]; adr
    have b8 : B.r .r8 = BitVec.ofNat 64 nc := by rw [← hB]; states; cells [Abs.ret, r7, hhd.m48]
    have b13 : B.r .r13 = BitVec.ofNat 64 q := by rw [← hB]; states; cells [Abs.ret, hhd.m128]
    have ew : (2 * (a + b) + 1) / 2 = a + b := by omega
    have hcur : Cur K E B lo n s q (2 * (a + b) + 1) := ⟨⟨fun _ ↦ by rw [ew, hp0, seg_congr fun i _ ↦ bM _]; exact s1, fun _ ↦ by omega⟩, by omega, (by omega), by rw [ew, hp0]; exact hst.congr (fun i _ ↦ bM _) fun i _ _ ↦ bM _⟩
  · have e : s = 1 := by rw [ofN_inj (by omega) (by decide)] at hc2; have := t.s1; omega
    subst e
    exact c2 B st' (2 * (a + b) + 1) ⟨hdb', hnx', hcur, fun _ ↦ rfl, bbx, b11, b14, by rw [← hB]; states; cells [Abs.ret], b8, b13⟩ hR2 hs2
  · have e : 2 ≤ s := by rw [ofN_inj (by omega) (by decide)] at hc2; omega
    exact c1 B st' (2 * (a + b) + 1) e ⟨hdb', hhd', hnx', hcur, e, bbx, b11, b14, by rw [← hB]; states; cells [Abs.ret, r9], b8, b13, fun h ↦ by rw [← hB]; states; cells [Abs.ret, r8]; exact hhd.m88 h⟩ hR2 hs2

/-- The slice's words are blocks. -/
theorem DB.inP (h : DB Z K A0 A lo n g) (hP : ∀ i < n, A0.M (.v (lo + i)) ∈ Z.P) : ∀ i < n, A.M (.v (lo + i)) ∈ Z.P := fun i hi ↦ by
  obtain ⟨j, hj, e⟩ := List.mem_map.mp (h.perm.subset (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))
  rw [← e]; exact hP j (List.mem_range.mp hj)

omit [Host] in
/-- From an unsorted run to the lazy mode's `quicksort`. -/
theorem RunOk.lazy {w : Nat} {p : Nat} (h : RunOk K E A p w) (h2 : w % 2 = 0) : E = false := by
  cases E with
  | false => rfl
  | true => have := h.2 rfl; omega

set_option maxHeartbeats 2000000 in
/-- **The right run sorted** (317), then the merge. -/
theorem two_right (e : Env0 rt k S Sc Z R m E lo n g) (hP : ∀ i < n, A0.M (.v (lo + i)) ∈ Z.P) (hE : E = false) (t : Two Z K E A0 A lo n g s q a b nc True False) (h11 : A.r .r11 = BitVec.ofNat 64 Z.NB) {st : MachineState} (hR : Rel Z A m st.data) (hpc : st.pc = Host.addrOf (k + 317))
    (c1 : ∀ B st' c, 2 ≤ s → MS Z K E A0 B lo n g s q c nc → Rel Z B m st'.data → st'.pc = Host.addrOf (k + 261) → Eventually (step1 Host.exe) Q st')
    (c2 : ∀ B st' c, PS Z K E A0 B lo n g 1 q c nc → Rel Z B m st'.data → st'.pc = Host.addrOf (k + 408) → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have qn := t.qn; have ab := t.ab; have a11 := t.a11; have b1 := t.b1; have hN := e.hN; have hNB := e.hNB; have hn := e.hn
  have hF := e.hF
  have hY := e.hb.base.ok
  refine go (ri := 331) (A := A.ret (k + 331)) (ls := [.f 0, .f4 76, .f 80]) e.hp w317 (by decide +kernel) hY rfl (hR.ret _) hpc (rsL_ok hF) rsL_ap (rsL_al (A := A.ret (k + 331)) t.rsp) ?_
  refine ⟨fun st1 hR1 _ hs1 ↦ ?_, trivial⟩
  generalize hB : Cells.next _ _ _ = B at hR1
  have bM : ∀ l, l ≠ .f 0 → B.M l = A.M l := fun l hl ↦ by rw [← hB]; states; cells [Abs.ret, hl]
  have br : ∀ r ∈ [Reg64.rbx, .r12, .rbp, .r13, .r15], B.r r = A.r r := fun r hr ↦ by rw [← hB]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> (states; cells [Abs.ret])
  have bv : ∀ i, B.M (.v i) = A.M (.v i) := fun i ↦ bM _ (by simp)
  have bs : ∀ p l, seg B.M .v p l = seg A.M .v p l := fun p l ↦ List.map_congr_left fun i _ ↦ bv _
  refine callQ (N := 256) (L := 16) (lo := lo + (q - b)) (n := b) (K := K) (e.hqs hE) e.hb e.hS (by decide) (by rw [hF.q]; decide) (.inl (by rw [hF.h1]; decide)) hR1 hs1.1 (by rw [← hB]; states; cells [Abs.ret, t.rsp]; adz) ((bM _ (by simp)).trans t.hg)
    ⟨by omega, by omega, by omega, by omega, fun i hi ↦ by rw [bv, Nat.add_assoc]; exact t.toDB.inP hP _ (by omega), fun p hp ↦ (bM _ (by simp)).trans (t.k p hp), by rw [bs]; exact t.sub _ _ (by omega),
      by rw [← hB]; states; cells [Abs.ret, t.r12, t.r13]; adi, by rw [← hB]; states; cells [Abs.ret, t.rbp], by rw [← hB]; states; cells [Abs.ret, t.rbx], by rw [← hB]; states; cells [Abs.ret, h11], by rw [← hB]; states; cells [Abs.ret, t.rbp]; exact lim_le (by omega)⟩
    none (by simp) (.inl (by rw [← hB]; states; cells [Abs.ret])) fun D st2 hR2 hpc2 d1 d2 d3 d4 ↦ ?_
  have hpc2 := hpc2.trans hs1.2
  have dl : ∀ l, Z.OkR l 1 → (∀ i, l ≠ .v i) → (∀ i, l ≠ .b i) → l ≠ .f 0 → D.M l = A.M l := fun l h1 h2 h3 h4 ↦ (d4 l h1 h2 h3 h4).trans (bM l h4)
  have dv : ∀ i < Z.N, i < lo + (q - b) ∨ lo + (q - b) + b ≤ i → D.M (.v i) = A.M (.v i) := fun i h1 h2 ↦ (d3.out i h1 h2).trans (bv i)
  have t2 : Two Z K E A0 D lo n g s q a b nc True True := t.step hF hN hn dl (fun r hr ↦ (d2 r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl)).trans (br r hr)) d1
    (t.toVIn.step (by omega) (by omega) hN d3.srt.stb (by rw [← bs]; exact d3.perm) dv) (fun i h1 h2 ↦ dv i h1 (by omega)) (fun _ ↦ by rw [seg_congr fun i hi ↦ dv _ (by omega) (.inl (by omega))]; exact t.hl trivial) fun _ ↦ d3.srt
  refine go (ri := 0) (A := D.ret (k + 0)) (ls := [.f 0, .f4 76, .f 80]) e.hp w331 (by decide +kernel) hY rfl (hR2.ret _) hpc2 (rsL_ok hF) rsL_ap (rsL_al (A := D.ret (k + 0)) d1) ?_
  refine ⟨fun st3 hR3 hc3 hs3 ↦ ?_, fun st3 hR3 hc3 hs3 ↦ ?_, trivial⟩
  all_goals cells [Abs.ret, t2.rbp, BitVec.and_self] at hc3; rw [ofN_inj (by omega) (by decide)] at hc3
  · omega
  · generalize hC : Cells.next _ _ _ = C at hR3
    have cM : ∀ l, C.M l = D.M l := fun l ↦ by rw [← hC]; states; cells [Abs.ret]
    refine two_merge e hP (t2.step hF hN hn (fun l _ _ _ _ ↦ cM l) (fun r hr ↦ by rw [← hC]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> (states; cells [Abs.ret])) (by rw [← hC]; states; cells [Abs.ret, d1]) (t2.toVIn.same hN fun i _ ↦ cM _)
      (fun i _ _ ↦ cM _) (fun h ↦ by rw [seg_congr fun i hi ↦ cM _]; exact t2.hl h) fun h ↦ by rw [seg_congr fun i hi ↦ cM _]; exact t2.hr h) (by rw [← hC]; states; cells [Abs.ret, t2.f32]) hR3 hs3 c1 c2

set_option maxHeartbeats 2000000 in
/-- **Both sorted** (293): to the merge. -/
theorem two_both (e : Env0 rt k S Sc Z R m E lo n g) (hP : ∀ i < n, A0.M (.v (lo + i)) ∈ Z.P) (t : Two Z K E A0 A lo n g s q a b nc True True) (h11 : A.r .r11 = BitVec.ofNat 64 Z.NB) {st : MachineState} (hR : Rel Z A m st.data) (hpc : st.pc = Host.addrOf (k + 293))
    (c1 : ∀ B st' c, 2 ≤ s → MS Z K E A0 B lo n g s q c nc → Rel Z B m st'.data → st'.pc = Host.addrOf (k + 261) → Eventually (step1 Host.exe) Q st')
    (c2 : ∀ B st' c, PS Z K E A0 B lo n g 1 q c nc → Rel Z B m st'.data → st'.pc = Host.addrOf (k + 408) → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have qn := t.qn; have ab := t.ab; have b1 := t.b1; have hN := e.hN; have hn := e.hn
  have hF := e.hF
  refine go (ri := 0) (A := A.ret (k + 0)) (ls := [.f 0, .f4 76, .f 80]) e.hp w293 (by decide +kernel) e.hb.base.ok rfl (hR.ret _) hpc (rsL_ok hF) rsL_ap (rsL_al (A := A.ret (k + 0)) t.rsp) ?_
  refine ⟨fun st3 hR3 hc3 hs3 ↦ ?_, fun st3 hR3 hc3 hs3 ↦ ?_, trivial⟩
  all_goals cells [Abs.ret, t.rbp, BitVec.and_self] at hc3; rw [ofN_inj (by omega) (by decide)] at hc3
  · generalize hC : Cells.next _ _ _ = C at hR3
    have cM : ∀ l, C.M l = A.M l := fun l ↦ by rw [← hC]; states; cells [Abs.ret]
    refine two_merge e hP (t.step hF hN hn (fun l _ _ _ _ ↦ cM l) (fun r hr ↦ by rw [← hC]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> (states; cells [Abs.ret])) (by rw [← hC]; states; cells [Abs.ret, t.rsp]) (t.toVIn.same hN fun i _ ↦ cM _)
      (fun i _ _ ↦ cM _) (fun h ↦ by rw [seg_congr fun i hi ↦ cM _]; exact t.hl h) fun h ↦ by rw [seg_congr fun i hi ↦ cM _]; exact t.hr h) (by rw [← hC]; states; cells [Abs.ret, h11]) hR3 hs3 c1 c2
  · omega

set_option maxHeartbeats 2000000 in
/-- **The left run sorted** (the call before 312), then the right one if it is not. -/
theorem two_left (e : Env0 rt k S Sc Z R m E lo n g) (hP : ∀ i < n, A0.M (.v (lo + i)) ∈ Z.P) (hE : E = false) (t : Two Z K E A0 (upR A (Z.fb + 8#64)) lo n g s q a b nc False (c % 2 = 1)) {st : MachineState} (hR : Rel Z A m st.data) (hpc : st.pc = Kraken.label! qsLabel ∧ retOf st.data = Host.addrOf (k + 312))
    (h14 : A.r .r14 = BitVec.ofNat 64 c) (hsp : A.r .rsp = Z.fb) (rdi : A.r .rdi = A.r .r13) (rsi : A.r .rsi = BitVec.ofNat 64 a) (rdx : A.r .rdx = Z.b) (rcx : A.r .rcx = BitVec.ofNat 64 Z.NB) (r8 : ∃ e ≤ 16, uop .trunc .W32 (A.r .r8) = BitVec.ofNat 64 e) (r9 : A.r .r9 = 0#64)
    (c1 : ∀ B st' c, 2 ≤ s → MS Z K E A0 B lo n g s q c nc → Rel Z B m st'.data → st'.pc = Host.addrOf (k + 261) → Eventually (step1 Host.exe) Q st')
    (c2 : ∀ B st' c, PS Z K E A0 B lo n g 1 q c nc → Rel Z B m st'.data → st'.pc = Host.addrOf (k + 408) → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have qn := t.qn; have ab := t.ab; have a11 := t.a11; have b1 := t.b1; have hN := e.hN; have hNB := e.hNB; have hn := e.hn
  have hF := e.hF
  have hY := e.hb.base.ok
  refine callQ (N := 256) (L := 16) (lo := lo + (q - (a + b))) (n := a) (K := K) (e.hqs hE) e.hb e.hS (by decide) (by rw [hF.q]; decide) (.inl (by rw [hF.h1]; decide)) hR hpc.1 hsp t.hg
    ⟨by omega, by omega, by omega, by omega, fun i hi ↦ by rw [Nat.add_assoc]; exact t.toDB.inP hP _ (by omega), t.k, t.sub _ _ (by omega), rdi.trans t.r13, rsi, rdx, rcx, r8⟩
    none (by simp) (.inl r9) fun D st2 hR2 hpc2 d1 d2 d3 d4 ↦ ?_
  have hpc2 := hpc2.trans hpc.2
  have dv : ∀ i < Z.N, i < lo + (q - (a + b)) ∨ lo + (q - (a + b)) + a ≤ i → D.M (.v i) = A.M (.v i) := d3.out
  have t2 : Two Z K E A0 D lo n g s q a b nc True (c % 2 = 1) := t.step hF hN hn d4 (fun r hr ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact d2 _ rfl) d1
    (t.toVIn.step (by omega) (by omega) hN d3.srt.stb d3.perm dv) (fun i h1 h2 ↦ dv i h1 (by omega)) (fun _ ↦ d3.srt) fun h ↦ by rw [seg_congr fun i hi ↦ dv _ (by omega) (.inr (by omega))]; exact t.hr h
  have d14 : D.r .r14 = BitVec.ofNat 64 c := (d2 _ rfl).trans h14
  refine go (ri := 0) (A := D.ret (k + 0)) (ls := [.f 0, .f4 76, .f 80]) e.hp w312 (by decide +kernel) hY rfl (hR2.ret _) hpc2 (rsL_ok hF) rsL_ap (rsL_al (A := D.ret (k + 0)) d1) ?_
  refine ⟨fun st3 hR3 hc3 hs3 ↦ ?_, fun st3 hR3 hc3 hs3 ↦ ?_, trivial⟩
  all_goals
    cells [Abs.ret, d14, even8] at hc3
    generalize hC : Cells.next _ _ _ = C at hR3
    have cM : ∀ l, C.M l = D.M l := fun l ↦ by rw [← hC]; states; cells [Abs.ret]
    have c11 : C.r .r11 = BitVec.ofNat 64 Z.NB := by rw [← hC]; states; cells [Abs.ret, t2.f32]
    have mk : ∀ sr' : Prop, (sr' → c % 2 = 1) → Two Z K E A0 C lo n g s q a b nc True sr' := fun sr' hs ↦ t2.step hF hN hn (fun l _ _ _ _ ↦ cM l) (fun r hr ↦ by rw [← hC]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> (states; cells [Abs.ret])) (by rw [← hC]; states; cells [Abs.ret, d1]) (t2.toVIn.same hN fun i _ ↦ cM _)
      (fun i _ _ ↦ cM _) (fun h ↦ by rw [seg_congr fun i hi ↦ cM _]; exact t2.hl h) fun h ↦ by rw [seg_congr fun i hi ↦ cM _]; exact t2.hr (hs h)
  · exact two_both e hP (mk True fun _ ↦ by omega) c11 hR3 hs3 c1 c2
  · exact two_right e hP hE (mk False False.elim) c11 hR3 hs3 c1 c2

omit [Host] in
theorem ult8_zero (x : BitVec 64) : cop .ult .W8 x 0#64 = false := by
  show BitVec.ult (low .W8 x) (low .W8 0#64) = false
  simp [BitVec.ult, low]

set_option maxHeartbeats 4000000 in
/-- **The merge loop** (261), to the push. -/
theorem merge_loop (e : Env0 rt k S Sc Z R m E lo n g) (hP : ∀ i < n, A0.M (.v (lo + i)) ∈ Z.P) (c2 : ∀ B st' s' c, 1 ≤ s' → PS Z K E A0 B lo n g s' q c nc → Rel Z B m st'.data → st'.pc = Host.addrOf (k + 408) → Eventually (step1 Host.exe) Q st') :
    ∀ s A c st, MS Z K E A0 A lo n g s q c nc → Rel Z A m st.data → st.pc = Host.addrOf (k + 261) → Eventually (step1 Host.exe) Q st := by
  intro s
  induction s with
  | zero => intro A c st h; have := h.s2; omega
  | succ s ih =>
  intro A c st h hR hpc
  have hF := e.hF
  have hY := e.hb.base.ok
  have hN := e.hN; have hNB := e.hNB; have hn := e.hn; have qn := h.qn; have s2 := h.s2
  obtain ⟨w, w1, w2, w3, w4, w5⟩ := h.st
  have hle := h.le
  have hge := h.ge
  have w3 : 11 ≤ w / 2 := by omega
  have hsl := w5.le
  have cb : c < 2 ^ 64 := by omega
  have wb : w < 2 ^ 64 := by omega
  have f72 := h.r9
  have sc : c / 2 ≤ 256 := by omega
  have c0 : 1 ≤ c / 2 := by omega
  have e1 : BitVec.ofNat 64 (w / 2) + BitVec.ofNat 64 (c / 2) = BitVec.ofNat 64 (w / 2 + c / 2) := (BitVec.ofNat_add _ _).symm
  have shw : bop .shr .W64 (BitVec.ofNat 64 w) 1#64 = BitVec.ofNat 64 (w / 2) := shr_nat (j := 1) wb (by decide)
  have shc : bop .shr .W64 (BitVec.ofNat 64 c) 1#64 = BitVec.ofNat 64 (c / 2) := shr_nat (j := 1) cb (by decide)
  have c1' : ∀ B st' c, 2 ≤ s → MS Z K E A0 B lo n g s q c nc → Rel Z B m st'.data → st'.pc = Host.addrOf (k + 261) → Eventually (step1 Host.exe) Q st' := fun B st' c _ h1 h2 h3 ↦ ih B c st' h1 h2 h3
  have c2' : ∀ B st' c, PS Z K E A0 B lo n g 1 q c nc → Rel Z B m st'.data → st'.pc = Host.addrOf (k + 408) → Eventually (step1 Host.exe) Q st' := fun B st' c ↦ c2 B st' 1 c (Nat.le_refl _)
  -- the state for the two runs
  have mk : ∀ B : Abs, ∀ sp, B.M (.f 64) = BitVec.ofNat 64 s → (∀ l, l ≠ .f 0 → l ≠ .f 64 → B.M l = A.M l) → B.r .rbx = Z.b → B.r .r12 = BitVec.ofNat 64 (w / 2) → B.r .rbp = BitVec.ofNat 64 (c / 2) → B.r .r13 = Z.v + BitVec.ofNat 64 (8 * (lo + (q - (w / 2 + c / 2)))) →
      B.r .r15 = BitVec.ofNat 64 (w / 2 + c / 2) → sp = Z.fb + 8#64 → ∀ sl sr : Prop, (sl → w % 2 = 1) → (sr → c % 2 = 1) → Two Z K E A0 (upR B sp) lo n g s q (w / 2) (c / 2) nc sl sr := by
    intro B sp b1 bM b2 b3 b4 b5 b6 b7 sl sr h1 h2
    have bv : ∀ i, B.M (.v i) = A.M (.v i) := fun i ↦ bM _ (by simp) (by simp)
    have bs : ∀ p l, seg B.M .v p l = seg A.M .v p l := fun p l ↦ List.map_congr_left fun i _ ↦ bv _
    exact { h.toDB.step (B := upR B sp) (fun l h3 h4 h5 h6 ↦ bM l (fun e ↦ by subst e; cases h3) (fun e ↦ by subst e; cases h3)) hF b7 (h.toVIn.same hN fun i _ ↦ bv i),
      h.toHd.of (B := upR B sp) (fun o ho ↦ bM _ (by simp only [ne_eq, Loc.f.injEq]; rintro rfl; revert ho; decide) (by simp only [ne_eq, Loc.f.injEq]; rintro rfl; revert ho; decide)),
      h.toNxt.of (B := upR B sp) (fun i _ _ ↦ bv i) with
      s1 := by omega, a11 := w3, b1 := c0, ab := by omega
      st := by rw [show q - (w / 2 + c / 2) = q - c / 2 - w / 2 by omega]; exact w5.congr (fun i hi ↦ bM _ (by simp only [ne_eq, Loc.f.injEq]; omega) (by simp only [ne_eq, Loc.f.injEq]; omega)) fun i _ _ ↦ bv i
      hl := fun h ↦ by rw [show q - (w / 2 + c / 2) = q - c / 2 - w / 2 by omega]; show Srt K (seg B.M _ _ _); rw [bs]; exact w4.1 (h1 h)
      hr := fun h' ↦ by show Srt K (seg B.M _ _ _); rw [bs]; exact h.run.1 (h2 h')
      m64 := b1, rbx := b2, r12 := b3, rbp := b4, r13 := b5, r15 := b6 }
  have up0 : ∀ B : Abs, B.r .rsp = Z.fb + 8#64 → upR B (Z.fb + 8#64) = B := fun B h ↦ by
    unfold upR; congr 1; funext r; split
    · rename_i e; rw [e, h]
    · rfl
  refine go (ri := 312) (A := A.ret (k + 312)) (ls := [.f 0, .f4 76, .f 80, .f1 (141 + (s + 1)), .f (208 + 8 * s)]) e.hp w261 (by decide +kernel) hY rfl (hR.ret _) hpc ?_ ?_ ?_ ?_
  · simp only [rsT, rsL, List.cons_append, List.nil_append, OkAll, Ctx.OkR, Loc.sz, Loc.wr, hF.F, hF.h1, hF.h2, hF.q, and_true, true_and]; and_intros <;> first | omega | trivial | (left; trivial) | (right; trivial)
  · simp [rsT, rsL, ApAll, ApOne, Loc.Apart]; omega
  · simp only [rsT, rsL, List.cons_append, List.nil_append, AlAll, AlOne, and_true]
    with_reducible and_intros
    all_goals cells [Abs.ret, Ctx.addr, h.rsp, h.r9]
    all_goals adi
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    all_goals
      intro st' hR2 hc2 hs2
      cells [Abs.ret, w1, h.r14, h.r11, h.r9, shw, shc, e1, BitVec.toNat_ofNat, even8, even_or] at hc2
      generalize hB : Cells.next _ _ _ = B at hR2
    · have qe : q ≠ n := fun h' ↦ by rw [h.rdx h', ult8_zero] at hc2; cases hc2
      have bM : ∀ l, B.M l = A.M l := fun l ↦ by rw [← hB]; states; cells [Abs.ret]
      have bdb : DB Z K A0 B lo n g := h.toDB.step (fun l _ _ _ _ ↦ bM l) hF (by rw [← hB]; states; cells [Abs.ret, h.rsp]) (h.toVIn.same hN fun i _ ↦ bM _)
      have bnx : Nxt Z K E B lo n q nc := h.toNxt.of fun i _ _ ↦ bM _
      have b0 : B.r .rbx = Z.b := by rw [← hB]; states; cells [Abs.ret, h.rbx]
      have b1 : B.r .r11 = BitVec.ofNat 64 Z.NB := by rw [← hB]; states; cells [Abs.ret, h.r11]
      have b2 : B.r .r8 = BitVec.ofNat 64 nc := by rw [← hB]; states; cells [Abs.ret, h.r8]
      have b3 : B.r .r13 = BitVec.ofNat 64 q := by rw [← hB]; states; cells [Abs.ret, h.r13]
      exact c2 B st' (s + 1) c (by omega) ⟨bdb, bnx, ⟨h.run.congr fun i _ _ ↦ bM _, h.le, h.ge, h.st.congr (fun i _ ↦ bM _) fun i _ _ ↦ bM _⟩, fun h ↦ absurd h qe, b0, b1, by rw [← hB]; states; cells [Abs.ret, h.r14], by rw [← hB]; states; cells [Abs.ret, h.r9], b2, b3⟩ hR2 hs2
    · have t := mk B (Z.fb + 8#64) (by rw [← hB]; states; cells [Abs.ret, h.r9, Nat.reduceMul, Nat.reduceEqDiff]; adr) (fun l h1 h2 ↦ by rw [← hB]; states; cells [Abs.ret, Nat.reduceMul, h1, h2]) (by rw [← hB]; states; cells [Abs.ret, h.rbx]) (by rw [← hB]; states; cells [Abs.ret, w1, shw]) (by rw [← hB]; states; cells [Abs.ret, h.r14, shc]) (by rw [← hB]; states; cells [Abs.ret, w1, h.r14, h.f24, h.r13, shw, shc, e1]; adi)
          (by rw [← hB]; states; cells [Abs.ret, w1, h.r14, shw, shc, e1]) rfl False (c % 2 = 1) False.elim id
      exact two_left e hP (w4.lazy (by omega)) t hR2 hs2 (by rw [← hB]; states; cells [Abs.ret, h.r14]) (by rw [← hB]; states; cells [Abs.ret, h.rsp]; adz) (by rw [← hB]; states; cells [Abs.ret]) (by rw [← hB]; states; cells [Abs.ret, w1, shw]) (by rw [← hB]; states; cells [Abs.ret, h.rbx])
        (by rw [← hB]; states; cells [Abs.ret, h.r11]) (by rw [← hB]; states; cells [Abs.ret, w1, shw]; exact lim_le (by omega)) (by rw [← hB]; states; cells [Abs.ret]) c1' c2'
    · have bsp : B.r .rsp = Z.fb + 8#64 := by rw [← hB]; states; cells [Abs.ret, h.rsp]
      have t := mk B (B.r .rsp) (by rw [← hB]; states; cells [Abs.ret, h.r9, Nat.reduceMul, Nat.reduceEqDiff]; adr) (fun l h1 h2 ↦ by rw [← hB]; states; cells [Abs.ret, Nat.reduceMul, h1, h2]) (by rw [← hB]; states; cells [Abs.ret, h.rbx]) (by rw [← hB]; states; cells [Abs.ret, w1, shw]) (by rw [← hB]; states; cells [Abs.ret, h.r14, shc]) (by rw [← hB]; states; cells [Abs.ret, w1, h.r14, h.f24, h.r13, shw, shc, e1]; adi)
          (by rw [← hB]; states; cells [Abs.ret, w1, h.r14, shw, shc, e1]) bsp True False (fun _ ↦ by omega) False.elim
      rw [bsp, up0 B bsp] at t
      exact two_right e hP (h.run.lazy (by omega)) t (by rw [← hB]; states; cells [Abs.ret, h.r11]) hR2 hs2 c1' c2'
    · have bsp : B.r .rsp = Z.fb + 8#64 := by rw [← hB]; states; cells [Abs.ret, h.rsp]
      have t := mk B (B.r .rsp) (by rw [← hB]; states; cells [Abs.ret, h.r9, Nat.reduceMul, Nat.reduceEqDiff]; adr) (fun l h1 h2 ↦ by rw [← hB]; states; cells [Abs.ret, Nat.reduceMul, h1, h2]) (by rw [← hB]; states; cells [Abs.ret, h.rbx]) (by rw [← hB]; states; cells [Abs.ret, w1, shw]) (by rw [← hB]; states; cells [Abs.ret, h.r14, shc]) (by rw [← hB]; states; cells [Abs.ret, w1, h.r14, h.f24, h.r13, shw, shc, e1]; adi)
          (by rw [← hB]; states; cells [Abs.ret, w1, h.r14, shw, shc, e1]) bsp True True (fun _ ↦ by omega) (fun _ ↦ by omega)
      rw [bsp, up0 B bsp] at t
      exact two_both e hP t (by rw [← hB]; states; cells [Abs.ret, h.r11]) hR2 hs2 c1' c2'
    · have t := mk B (Z.fb + 8#64) (by rw [← hB]; states; cells [Abs.ret, h.r9, Nat.reduceMul, Nat.reduceEqDiff]; adr) (fun l h1 h2 ↦ by rw [← hB]; states; cells [Abs.ret, Nat.reduceMul, h1, h2]) (by rw [← hB]; states; cells [Abs.ret, h.rbx]) (by rw [← hB]; states; cells [Abs.ret, w1, shw]) (by rw [← hB]; states; cells [Abs.ret, h.r14, shc]) (by rw [← hB]; states; cells [Abs.ret, w1, h.r14, h.f24, h.r13, shw, shc, e1]; adi)
          (by rw [← hB]; states; cells [Abs.ret, w1, h.r14, shw, shc, e1]) rfl False (c % 2 = 1) False.elim id
      exact two_left e hP (w4.lazy (by omega)) t hR2 hs2 (by rw [← hB]; states; cells [Abs.ret, h.r14]) (by rw [← hB]; states; cells [Abs.ret, h.rsp]; adz) (by rw [← hB]; states; cells [Abs.ret]) (by rw [← hB]; states; cells [Abs.ret, w1, shw]) (by rw [← hB]; states; cells [Abs.ret, h.rbx])
        (by rw [← hB]; states; cells [Abs.ret, h.r11]) (by rw [← hB]; states; cells [Abs.ret, w1, shw]; exact lim_le (by omega)) (by rw [← hB]; states; cells [Abs.ret]) c1' c2'
    · have bsp : B.r .rsp = Z.fb + 8#64 := by rw [← hB]; states; cells [Abs.ret, h.rsp]
      have t := mk B (B.r .rsp) (by rw [← hB]; states; cells [Abs.ret, h.r9, Nat.reduceMul, Nat.reduceEqDiff]; adr) (fun l h1 h2 ↦ by rw [← hB]; states; cells [Abs.ret, Nat.reduceMul, h1, h2]) (by rw [← hB]; states; cells [Abs.ret, h.rbx]) (by rw [← hB]; states; cells [Abs.ret, w1, shw]) (by rw [← hB]; states; cells [Abs.ret, h.r14, shc]) (by rw [← hB]; states; cells [Abs.ret, w1, h.r14, h.f24, h.r13, shw, shc, e1]; adi)
          (by rw [← hB]; states; cells [Abs.ret, w1, h.r14, shw, shc, e1]) bsp True False (fun _ ↦ by omega) False.elim
      rw [bsp, up0 B bsp] at t
      exact two_right e hP (h.run.lazy (by omega)) t (by rw [← hB]; states; cells [Abs.ret, h.r11]) hR2 hs2 c1' c2'
    · have bsp : B.r .rsp = Z.fb + 8#64 := by rw [← hB]; states; cells [Abs.ret, h.rsp]
      have t := mk B (B.r .rsp) (by rw [← hB]; states; cells [Abs.ret, h.r9, Nat.reduceMul, Nat.reduceEqDiff]; adr) (fun l h1 h2 ↦ by rw [← hB]; states; cells [Abs.ret, Nat.reduceMul, h1, h2]) (by rw [← hB]; states; cells [Abs.ret, h.rbx]) (by rw [← hB]; states; cells [Abs.ret, w1, shw]) (by rw [← hB]; states; cells [Abs.ret, h.r14, shc]) (by rw [← hB]; states; cells [Abs.ret, w1, h.r14, h.f24, h.r13, shw, shc, e1]; adi)
          (by rw [← hB]; states; cells [Abs.ret, w1, h.r14, shw, shc, e1]) bsp True True (fun _ ↦ by omega) (fun _ ↦ by omega)
      rw [bsp, up0 B bsp] at t
      exact two_both e hP t (by rw [← hB]; states; cells [Abs.ret, h.r11]) hR2 hs2 c1' c2'
    · -- two unsorted runs that the scratch holds are one unsorted run
      have bM : ∀ l, B.M l = A.M l := fun l ↦ by rw [← hB]; states; cells [Abs.ret]
      have bdb : DB Z K A0 B lo n g := h.toDB.step (fun l _ _ _ _ ↦ bM l) hF (by rw [← hB]; states; cells [Abs.ret, h.rsp]) (h.toVIn.same hN fun i _ ↦ bM _)
      have bnx : Nxt Z K E B lo n q nc := h.toNxt.of fun i _ _ ↦ bM _
      have b0 : B.r .rbx = Z.b := by rw [← hB]; states; cells [Abs.ret, h.rbx]
      have b1 : B.r .r11 = BitVec.ofNat 64 Z.NB := by rw [← hB]; states; cells [Abs.ret, h.r11]
      have b2 : B.r .r8 = BitVec.ofNat 64 nc := by rw [← hB]; states; cells [Abs.ret, h.r8]
      have b3 : B.r .r13 = BitVec.ofNat 64 q := by rw [← hB]; states; cells [Abs.ret, h.r13]
      have b4 : B.r .r14 = BitVec.ofNat 64 (2 * (w / 2 + c / 2)) := by rw [← hB]; states; cells [Abs.ret, w1, h.r14, shw, shc, e1]; adr
      have ew : 2 * (w / 2 + c / 2) / 2 = w / 2 + c / 2 := by omega
      have bcur : Cur K E B lo n s q (2 * (w / 2 + c / 2)) := ⟨⟨fun h ↦ by omega, fun h ↦ by have := w4.2 h; omega⟩, by omega, (by omega), by rw [ew, show q - (w / 2 + c / 2) = q - c / 2 - w / 2 by omega]; exact w5.congr (fun i _ ↦ bM _) fun i _ _ ↦ bM _⟩
      have es : BitVec.ofNat 64 (s + 1) - 1#64 = BitVec.ofNat 64 s := by adr
      rw [es, ofN_inj (by omega) (by decide), BitVec.toNat_ofNat] at hc2
      exact ih B _ st' ⟨bdb, h.toHd.of fun o _ ↦ bM _, bnx, bcur, by omega, b0, b1, b4, by rw [← hB]; states; cells [Abs.ret, h.r9]; exact es, b2, b3, fun h' ↦ by rw [← hB]; states; cells [Abs.ret]; exact h.rdx h'⟩ hR2 hs2
    · have bM : ∀ l, B.M l = A.M l := fun l ↦ by rw [← hB]; states; cells [Abs.ret]
      have bdb : DB Z K A0 B lo n g := h.toDB.step (fun l _ _ _ _ ↦ bM l) hF (by rw [← hB]; states; cells [Abs.ret, h.rsp]) (h.toVIn.same hN fun i _ ↦ bM _)
      have bnx : Nxt Z K E B lo n q nc := h.toNxt.of fun i _ _ ↦ bM _
      have b0 : B.r .rbx = Z.b := by rw [← hB]; states; cells [Abs.ret, h.rbx]
      have b1 : B.r .r11 = BitVec.ofNat 64 Z.NB := by rw [← hB]; states; cells [Abs.ret, h.r11]
      have b2 : B.r .r8 = BitVec.ofNat 64 nc := by rw [← hB]; states; cells [Abs.ret, h.r8]
      have b3 : B.r .r13 = BitVec.ofNat 64 q := by rw [← hB]; states; cells [Abs.ret, h.r13]
      have b4 : B.r .r14 = BitVec.ofNat 64 (2 * (w / 2 + c / 2)) := by rw [← hB]; states; cells [Abs.ret, w1, h.r14, shw, shc, e1]; adr
      have ew : 2 * (w / 2 + c / 2) / 2 = w / 2 + c / 2 := by omega
      have bcur : Cur K E B lo n s q (2 * (w / 2 + c / 2)) := ⟨⟨fun h ↦ by omega, fun h ↦ by have := w4.2 h; omega⟩, by omega, (by omega), by rw [ew, show q - (w / 2 + c / 2) = q - c / 2 - w / 2 by omega]; exact w5.congr (fun i _ ↦ bM _) fun i _ _ ↦ bM _⟩
      have es : BitVec.ofNat 64 (s + 1) - 1#64 = BitVec.ofNat 64 s := by adr
      rw [es, ofN_inj (by omega) (by decide), BitVec.toNat_ofNat] at hc2
      obtain rfl : s = 1 := by omega
      exact c2 B st' 1 _ (by omega) ⟨bdb, bnx, bcur, fun _ ↦ rfl, b0, b1, b4, by rw [← hB]; states; cells [Abs.ret], b2, b3⟩ hR2 hs2

end

#guard_axioms merge_loop

end ProverAsm.Bus.X64.Sort.DriftB
