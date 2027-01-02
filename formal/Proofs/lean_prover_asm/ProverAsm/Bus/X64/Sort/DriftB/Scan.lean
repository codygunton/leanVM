module

public import ProverAsm.Bus.X64.Sort.DriftB.Two
public meta import ProverAsm.Bus.X64.Sort.Cells.Ev
public meta import ProverAsm.Bus.X64.Sort.DriftB.Walks
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafLeafBlockClosure04
import ProverAsm.Heavy

/-!
# `drift::sort<&LeafBlock>`: the next run goes on the stack

`SC`: while the next run, from word `q` on, is sought. `SS`: at the head of the outer loop (64). `FS`: after it (419), one run of all words. `next_run`: from a run found (221), the merges, the push, and either the head again with the run before it, or the end.
`short_run`: a part without a long run (73) gives a run of its own: in the eager mode sorted by `quicksort`, in the lazy one unsorted.
-/

namespace ProverAsm.Bus.X64.Sort.DriftB

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Bus.X64.Sort.Cells ProverAsm.Bus.X64.Sort.SmallB
open ProverX64V3Clmul.Bus.LeafLeafBlockClosure04

@[expose] public section

/-- **At the head** (64): the runs up to word `q`. -/
structure SS [Kraken.Labels] (Z : Ctx) (K : BitVec 64 → BitVec 64) (E : Bool) (A0 A : Abs) (lo n g s q c : Nat) : Prop extends DB Z K A0 A lo n g, Cur K E A lo n s q c where
  qn : q ≤ n
  s0 : s = 0 → q = 0
  rbx : A.r .rbx = Z.b
  r11 : A.r .r11 = BitVec.ofNat 64 Z.NB
  r14 : A.r .r14 = BitVec.ofNat 64 c
  r9 : A.r .r9 = BitVec.ofNat 64 s
  r13 : A.r .r13 = BitVec.ofNat 64 q

/-- **While the next run is sought.** -/
structure SC [Kraken.Labels] (Z : Ctx) (K : BitVec 64 → BitVec 64) (E : Bool) (A0 A : Abs) (lo n g s q c : Nat) : Prop extends SS Z K E A0 A lo n g s q c where
  lt : q < n
  f8 : A.M (.f 8) = Z.v + BitVec.ofNat 64 (8 * (lo + q))

/-- **After the loop** (419): all words are one run. -/
structure FS [Kraken.Labels] (Z : Ctx) (K : BitVec 64 → BitVec 64) (E : Bool) (A0 A : Abs) (lo n g c : Nat) : Prop extends DB Z K A0 A lo n g where
  run : RunOk K E A lo c
  all : c / 2 = n
  rbx : A.r .rbx = Z.b
  r11 : A.r .r11 = BitVec.ofNat 64 Z.NB
  r14 : A.r .r14 = BitVec.ofNat 64 c

end

public section

sym_walk w64 := run code jumpTargets [73, 101, 261, 408] 64 (S0 rsL)
sym_walk w73 := run code jumpTargets [221] 73 (S0 rsL)
sym_walk w89 := run code jumpTargets [219] 89 (S0 rsL)
sym_walk w219 := run code jumpTargets [221] 219 (S0 [])
sym_walk w221 := run code jumpTargets [261, 408] 221 (S0 rsL)
sym_walk w408 := run code jumpTargets [64, 419] 408 (S0 rsP)

variable [Host] {rt : Runtime} {k S Sc : Nat} {Z : Ctx} {K : BitVec 64 → BitVec 64} {E : Bool} {A0 A B D : Abs} {m : MachineData} {R : BitVec 64} {lo n g s q c nc l : Nat} {Q : MachineState → Prop}

omit [Host] in
/-- The same after a step that leaves these cells and registers alone, the slice's words from `q` on apart. -/
theorem SS.of [Kraken.Labels] (h : SS Z K E A0 A lo n g s q c) (hF : DFrame Z) (hn : n ≤ 256) (hl : ∀ l, Z.OkR l 1 → (∀ i, l ≠ .v i) → (∀ i, l ≠ .b i) → (∀ o ≤ 8, l ≠ .f o) → B.M l = A.M l) (hr : ∀ r ∈ [Reg64.rsp, .rbx, .r11, .r14, .r9, .r13], B.r r = A.r r)
    (hv : VIn Z.N K A0 B lo n) (ho : ∀ i < lo + q, B.M (.v i) = A.M (.v i)) : SS Z K E A0 B lo n g s q c := by
  have qn := h.qn
  have sb := h.st.le
  have le := h.le
  exact { h.toDB.step (fun l h3 h4 h5 h6 ↦ hl l h6 (fun i e ↦ by subst e; cases h3) (fun i e ↦ by subst e; cases h3) (fun o ho e ↦ by subst e; revert h3; simp only [Fx, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; omega)) hF ((hr _ (by simp)).trans h.rsp) hv with
    run := h.run.congr fun i h1 h2 ↦ ho i (by omega)
    le := h.le, ge := h.ge
    st := h.st.congr (fun i hi ↦ hl _ (stk_ok hF (by omega)) (by simp) (by simp) fun o ho ↦ by simp only [ne_eq, Loc.f.injEq]; omega) fun i h1 h2 ↦ ho i (by omega)
    qn := h.qn, s0 := h.s0, rbx := (hr _ (by simp)).trans h.rbx, r11 := (hr _ (by simp)).trans h.r11, r14 := (hr _ (by simp)).trans h.r14, r9 := (hr _ (by simp)).trans h.r9, r13 := (hr _ (by simp)).trans h.r13 }

set_option maxHeartbeats 2000000 in
/-- **The push** (408): the head again, or the end. -/
theorem push_run (e : Env0 rt k S Sc Z R m E lo n g) (h : PS Z K E A0 A lo n g s q c nc) (ncb : nc < 2 ^ 20) (hs1 : 1 ≤ s ∨ q < n) {st : MachineState} (hR : Rel Z A m st.data) (hpc : st.pc = Host.addrOf (k + 408))
    (c1 : ∀ B st', q < n → SS Z K E A0 B lo n g (s + 1) (q + nc / 2) nc → Rel Z B m st'.data → st'.pc = Host.addrOf (k + 64) → Eventually (step1 Host.exe) Q st')
    (c2 : ∀ B st', FS Z K E A0 B lo n g c → Rel Z B m st'.data → st'.pc = Host.addrOf (k + 419) → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have hF := e.hF; have hN := e.hN; have hn := e.hn; have qn := h.qn; have sb := h.st.le; have hle := h.le; have hge := h.ge
  refine go (ri := 0) (A := A.ret (k + 0)) (ls := [.f 0, .f4 76, .f 80, .f (208 + 8 * s), .f1 (142 + s)]) e.hp w408 (by decide +kernel) e.hb.base.ok rfl (hR.ret _) hpc ?_ ?_ ?_ ?_
  · simp only [rsP, rsL, List.cons_append, List.nil_append, OkAll, Ctx.OkR, Loc.sz, Loc.wr, hF.F, hF.h1, hF.h2, hF.q, and_true, true_and]; and_intros <;> first | omega | trivial | (left; trivial) | (right; trivial)
  · simp [rsP, rsL, ApAll, ApOne, Loc.Apart]; omega
  · simp only [rsP, rsL, List.cons_append, List.nil_append, AlAll, AlOne, and_true]
    with_reducible and_intros
    all_goals cells [Abs.ret, Ctx.addr, h.rsp, h.r9]
    all_goals adi
  · have nx := h.nx
    refine ⟨?_, ?_, trivial⟩
    all_goals
      intro st' hR2 hc2 hs2
      cells [Abs.ret, h.f40, h.r13, BitVec.toNat_ofNat] at hc2
      rw [ofN_inj (by omega) (by omega)] at hc2
      generalize hB : Cells.next _ _ _ = B at hR2
      have bM : ∀ l, l ≠ .f (208 + 8 * s) → (∀ o, l ≠ .f1 o) → B.M l = A.M l := fun l h1 h2 ↦ by rw [← hB]; states; cells [Abs.ret, h1, h2]
      have bs : B.M (.f (208 + 8 * s)) = BitVec.ofNat 64 c := by rw [← hB]; states; cells [Abs.ret, h.r14]
      have bdb : DB Z K A0 B lo n g := h.toDB.step (fun l h1 h2 h3 h4 ↦ bM l (fun e ↦ by subst e; have := (h2 _ rfl).1; revert h1; simp only [Fx, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; omega) (fun o e ↦ by subst e; cases h1)) hF (by rw [← hB]; states; cells [Abs.ret, h.rsp]) (h.toVIn.same hN fun i _ ↦ bM _ (by simp) (by simp))
      have b0 : B.r .rbx = Z.b := by rw [← hB]; states; cells [Abs.ret, h.rbx]
      have b1 : B.r .r11 = BitVec.ofNat 64 Z.NB := by rw [← hB]; states; cells [Abs.ret, h.r11]
    · have e1 : q = n := by omega
      obtain rfl : s = 1 := h.sn e1
      obtain ⟨w, -, -, w3, -, w5⟩ := h.st
      have w5 : q - c / 2 - w / 2 = 0 := w5
      have w3 : w / 2 = 0 := w3.elim (fun h ↦ h.2) fun h ↦ absurd h.1 (by decide)
      refine c2 B st' ⟨bdb, ?_, by omega, b0, b1, by rw [← hB]; states; cells [Abs.ret, h.r14]⟩ hR2 hs2
      have := h.run
      rw [show lo + (q - c / 2) = lo by omega] at this
      exact this.congr fun i _ _ ↦ bM _ (by simp) (by simp)
    · have e1 : q < n := by omega
      obtain ⟨n1, n2, n3, n4⟩ := nx e1
      have shr1 : bop .shr .W64 (BitVec.ofNat 64 nc) 1#64 = BitVec.ofNat 64 (nc / 2) := shr_nat (j := 1) (by omega) (by decide)
      refine c1 B st' e1 { bdb with
        run := by rw [show q + nc / 2 - nc / 2 = q by omega]; exact n1.congr fun i _ _ ↦ bM _ (by simp) (by simp)
        le := by omega, ge := by omega
        st := by rw [show q + nc / 2 - nc / 2 = q by omega]; exact h.st.push hle (by omega) h.run bs (fun i hi ↦ bM _ (by simp only [ne_eq, Loc.f.injEq]; omega) (by simp)) fun i _ _ ↦ bM _ (by simp) (by simp)
        qn := n3, s0 := by omega, rbx := b0, r11 := b1, r14 := by rw [← hB]; states; cells [Abs.ret, h.r8]
        r9 := by rw [← hB]; states; cells [Abs.ret, h.r9]; adr
        r13 := by rw [← hB]; states; cells [Abs.ret, h.r13, h.r8, shr1]; adr } hR2 hs2


/-- What goes on after a run was found: the head with more words in runs, or the end. -/
@[expose] def Go (k : Nat) (Z : Ctx) (K : BitVec 64 → BitVec 64) (E : Bool) (A0 : Abs) (m : MachineData) (lo n g q : Nat) (Q : MachineState → Prop) : Prop :=
  (∀ s' q' c' B st', q < q' → SS Z K E A0 B lo n g s' q' c' → Rel Z B m st'.data → st'.pc = Host.addrOf (k + 64) → Eventually (step1 Host.exe) Q st') ∧
  ∀ c' B st', FS Z K E A0 B lo n g c' → Rel Z B m st'.data → st'.pc = Host.addrOf (k + 419) → Eventually (step1 Host.exe) Q st'

theorem after_push (e : Env0 rt k S Sc Z R m E lo n g) (w : Go k Z K E A0 m lo n g q Q) (h : PS Z K E A0 A lo n g s q c nc) (ncb : nc < 2 ^ 20) (hs1 : 1 ≤ s ∨ q < n) {st : MachineState} (hR : Rel Z A m st.data) (hpc : st.pc = Host.addrOf (k + 408)) : Eventually (step1 Host.exe) Q st :=
  push_run e h ncb hs1 hR hpc (fun B st' h1 h2 h3 h4 ↦ w.1 _ _ _ B st' (by have := (h.nx h1).2.1; omega) h2 h3 h4) fun B st' h2 h3 h4 ↦ w.2 _ B st' h2 h3 h4

set_option maxHeartbeats 2000000 in
/-- **From a run found** (221). -/
theorem next_run (e : Env0 rt k S Sc Z R m E lo n g) (hP : ∀ i < n, A0.M (.v (lo + i)) ∈ Z.P) (w : Go k Z K E A0 m lo n g q Q) (h : SC Z K E A0 A lo n g s q c) (hx : NxOk K E A lo n q nc) (h8 : A.r .r8 = BitVec.ofNat 64 nc) {st : MachineState} (hR : Rel Z A m st.data)
    (hpc : st.pc = Host.addrOf (k + 221)) : Eventually (step1 Host.exe) Q st := by
  have hF := e.hF; have hN := e.hN; have hn := e.hn; have lt := h.lt; have sb := h.st.le; have hle := h.le; have hge := h.ge
  have ncb : nc < 2 ^ 20 := by have := hx.2.2.1; omega
  refine go (ri := 0) (A := A.ret (k + 0)) (ls := [.f 0, .f4 76, .f 80]) e.hp w221 (by decide +kernel) e.hb.base.ok rfl (hR.ret _) hpc (rsL_ok hF) rsL_ap (rsL_al (A := A.ret (k + 0)) h.rsp) ?_
  refine ⟨?_, ?_, trivial⟩
  all_goals
    intro st' hR2 hc2 hs2
    cells [Abs.ret, h.r9, BitVec.toNat_ofNat] at hc2
    generalize hB : Cells.next _ _ _ = B at hR2
    have bM : ∀ l, l ≠ .f 48 → l ≠ .f 88 → l ≠ .f 120 → l ≠ .f 128 → B.M l = A.M l := fun l h1 h2 h3 h4 ↦ by rw [← hB]; states; cells [Abs.ret, Nat.reduceMul, Nat.reduceAdd, h1, h2, h3, h4]
    have bv : ∀ i, B.M (.v i) = A.M (.v i) := fun i ↦ bM _ (by simp) (by simp) (by simp) (by simp)
    have bdb : DB Z K A0 B lo n g := h.toDB.step (fun l h1 _ _ _ ↦ bM l (by rintro rfl; cases h1) (by rintro rfl; cases h1) (by rintro rfl; cases h1) (by rintro rfl; cases h1)) hF (by rw [← hB]; states; cells [Abs.ret, h.rsp]) (h.toVIn.same hN fun i _ ↦ bv i)
    have bcu : Cur K E B lo n s q c := ⟨h.run.congr fun i _ _ ↦ bv i, h.le, h.ge, h.st.congr (fun i _ ↦ bM _ (by simp only [ne_eq, Loc.f.injEq]; omega) (by simp only [ne_eq, Loc.f.injEq]; omega) (by simp only [ne_eq, Loc.f.injEq]; omega) (by simp only [ne_eq, Loc.f.injEq]; omega)) fun i _ _ ↦ bv i⟩
    have bnx : Nxt Z K E B lo n q nc := ⟨h.qn, fun _ ↦ ⟨hx.1.congr fun i _ _ ↦ bv i, hx.2⟩⟩
    have b0 : B.r .rbx = Z.b := by rw [← hB]; states; cells [Abs.ret, h.rbx]
    have b1 : B.r .r11 = BitVec.ofNat 64 Z.NB := by rw [← hB]; states; cells [Abs.ret, h.r11]
    have b2 : B.r .r14 = BitVec.ofNat 64 c := by rw [← hB]; states; cells [Abs.ret, h.r14]
    have b3 : B.r .r9 = BitVec.ofNat 64 s := by rw [← hB]; states; cells [Abs.ret, h.r9]
    have b4 : B.r .r8 = BitVec.ofNat 64 nc := by rw [← hB]; states; cells [Abs.ret, h8]
    have b5 : B.r .r13 = BitVec.ofNat 64 q := by rw [← hB]; states; cells [Abs.ret, h.r13]
  · exact after_push e w ⟨bdb, bnx, bcu, fun _ ↦ by omega, b0, b1, b2, b3, b4, b5⟩ ncb (.inr lt) hR2 hs2
  · have s2 : 2 ≤ s := by omega
    have hd : Hd Z B lo n q nc := by
      refine ⟨(bM _ (by simp) (by simp) (by simp) (by simp)).trans h.f8, ?_, fun _ ↦ by omega, ?_, ?_⟩
      · rw [← hB]; states; cells [Abs.ret, Nat.reduceMul, Nat.reduceAdd, Nat.reduceEqDiff, h8]
      · rw [← hB]; states; cells [Abs.ret, Nat.reduceMul, Nat.reduceAdd, Nat.reduceEqDiff, h.f112, h.r13]; adi
      · rw [← hB]; states; cells [Abs.ret, Nat.reduceMul, Nat.reduceAdd, Nat.reduceEqDiff, h.r13]
    exact merge_loop e hP (fun C st3 s' c' h1 h2 h3 h4 ↦ after_push e w h2 ncb (.inl h1) h3 h4) s B c st' ⟨bdb, hd, bnx, bcu, s2, b0, b1, b2, b3, b4, b5, fun _ ↦ by omega⟩ hR2 hs2

set_option maxHeartbeats 2000000 in
/-- **A sorted run of `l` words found** (219). -/
theorem sorted_run (e : Env0 rt k S Sc Z R m E lo n g) (hP : ∀ i < n, A0.M (.v (lo + i)) ∈ Z.P) (w : Go k Z K E A0 m lo n g q Q) (h : SC Z K E A0 A lo n g s q c) (l1 : 1 ≤ l) (l2 : q + l ≤ n) (l3 : 11 ≤ l ∨ q + l = n) (hs : Srt K (seg A.M .v (lo + q) l)) (hax : A.r .rax = BitVec.ofNat 64 l)
    {st : MachineState} (hR : Rel Z A m st.data) (hpc : st.pc = Host.addrOf (k + 219)) : Eventually (step1 Host.exe) Q st := by
  refine go (ri := 0) (A := A.ret (k + 0)) (ls := []) e.hp w219 (by decide +kernel) e.hb.base.ok rfl (hR.ret _) hpc trivial trivial trivial ?_
  refine ⟨fun st' hR2 _ hs2 ↦ ?_, trivial⟩
  generalize hB : Cells.next _ _ _ = B at hR2
  have bM : ∀ l, B.M l = A.M l := fun l ↦ by rw [← hB]; states; cells [Abs.ret]
  have h' : SC Z K E A0 B lo n g s q c := { h.toSS.of e.hF e.hn (fun l _ _ _ _ ↦ bM l) (fun r hr ↦ by rw [← hB]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> (states; cells [Abs.ret])) (h.toVIn.same e.hN fun i _ ↦ bM _) fun i _ ↦ bM _ with
    lt := h.lt, f8 := (bM _).trans h.f8 }
  have ew : (2 * l + 1) / 2 = l := by omega
  exact next_run e hP w h' (nc := 2 * l + 1) ⟨⟨fun _ ↦ by rw [ew, seg_congr fun i _ ↦ bM _]; exact hs, fun _ ↦ by omega⟩, by omega, by omega, by omega⟩ (by rw [← hB]; states; cells [Abs.ret, hax]; adr) hR2 hs2

set_option maxHeartbeats 2000000 in
/-- **No long run** (73): the next words are a run of their own. -/
theorem short_run (e : Env0 rt k S Sc Z R m E lo n g) (hE : cop .eq .W8 (Sym.bytesOf (A0.M (.f4 76)) 0 1) 0#64 = !E) (hP : ∀ i < n, A0.M (.v (lo + i)) ∈ Z.P) (w : Go k Z K E A0 m lo n g q Q) (h : SC Z K E A0 A lo n g s q c) (h8 : A.r .r8 = BitVec.ofNat 64 (n - q))
    {st : MachineState} (hR : Rel Z A m st.data) (hpc : st.pc = Host.addrOf (k + 73)) : Eventually (step1 Host.exe) Q st := by
  have hF := e.hF; have hN := e.hN; have hn := e.hn; have lt := h.lt; have hNB := e.hNB; have g1 := e.g11; have g2 := e.g64
  have hY := e.hb.base.ok
  refine go (ri := 89) (A := A.ret (k + 89)) (ls := [.f 0, .f4 76, .f 80]) e.hp w73 (by decide +kernel) hY rfl (hR.ret _) hpc (rsL_ok hF) rsL_ap (rsL_al (A := A.ret (k + 89)) h.rsp) ?_
  refine ⟨?_, ?_, trivial⟩
  all_goals
    intro st' hR2 hc2 hs2
    cells [Abs.ret, h.fl, Nat.reduceEqDiff, hE] at hc2
    generalize hB : Cells.next _ _ _ = B at hR2
  · have bM : ∀ l, B.M l = A.M l := fun l ↦ by rw [← hB]; states; cells [Abs.ret]
    have h' : SC Z K E A0 B lo n g s q c := { h.toSS.of hF hn (fun l _ _ _ _ ↦ bM l) (fun r hr ↦ by rw [← hB]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> (states; cells [Abs.ret])) (h.toVIn.same hN fun i _ ↦ bM _) fun i _ ↦ bM _ with
      lt := h.lt, f8 := (bM _).trans h.f8 }
    obtain ⟨l, el⟩ : ∃ l, min g (n - q) = l := ⟨_, rfl⟩
    have b8 : B.r .r8 = BitVec.ofNat 64 (2 * l) := by
      rw [← hB]; states; cells [Abs.ret, h.f16, h8, BitVec.toNat_ofNat]
      split <;> adr
    exact next_run e hP w h' (nc := 2 * l) ⟨⟨fun _ ↦ by omega, fun hh ↦ by rw [hh] at hc2; cases hc2⟩, by omega, by omega, by omega⟩ b8 hR2 hs2
  · obtain ⟨l, el⟩ : ∃ l, min 32 (n - q) = l := ⟨_, rfl⟩
    have bM : ∀ l, l ≠ .f 0 → B.M l = A.M l := fun l hl ↦ by rw [← hB]; states; cells [Abs.ret, hl]
    have bv : ∀ i, B.M (.v i) = A.M (.v i) := fun i ↦ bM _ (by simp)
    have bs : ∀ p l, seg B.M .v p l = seg A.M .v p l := fun p l ↦ List.map_congr_left fun i _ ↦ bv _
    have ev : (if ¬ n - q < 32 then BitVec.ofNat 64 32 else BitVec.ofNat 64 (n - q)) = BitVec.ofNat 64 l := by split <;> (congr 1; omega)
    have mq : (n - q) % 2 ^ 64 = n - q := Nat.mod_eq_of_lt (by omega)
    refine callQ (N := 32) (L := 0) (lo := lo + q) (n := l) (K := K) e.hqe e.hb e.hS (by decide) (by rw [hF.q]; decide) (.inl (by rw [hF.h1]; decide)) hR2 hs2.1 (by rw [← hB]; states; cells [Abs.ret, h.rsp]; adz) ((bM _ (by simp)).trans h.hg)
      ⟨by omega, by omega, by omega, by omega, fun i hi ↦ by rw [bv, Nat.add_assoc]; exact h.toDB.inP hP _ (by omega), fun p hp ↦ (bM _ (by simp)).trans (h.k p hp), by rw [bs]; exact h.sub _ _ (by omega),
        by rw [← hB]; states; cells [Abs.ret, h.f8], by rw [← hB]; states; cells [Abs.ret, h8, BitVec.toNat_ofNat, mq]; split <;> (congr 1; omega), by rw [← hB]; states; cells [Abs.ret, h.rbx], by rw [← hB]; states; cells [Abs.ret, h.r11], ⟨0, Nat.le_refl _, by rw [← hB]; states; cells [Abs.ret]; decide⟩⟩
      none (by simp) (.inl (by rw [← hB]; states; cells [Abs.ret])) fun D st2 hR3 hpc3 d1 d2 d3 d4 ↦ ?_
    have hpc3 := hpc3.trans hs2.2
    have d12 : D.r .r12 = BitVec.ofNat 64 l := (d2 _ rfl).trans (by rw [← hB]; states; cells [Abs.ret, h8, BitVec.toNat_ofNat, mq]; split <;> (congr 1; omega))
    have dl : ∀ l, Z.OkR l 1 → (∀ i, l ≠ .v i) → (∀ i, l ≠ .b i) → l ≠ .f 0 → D.M l = A.M l := fun l h1 h2 h3 h4 ↦ (d4 l h1 h2 h3 h4).trans (bM l h4)
    have dv : ∀ i < Z.N, i < lo + q ∨ lo + q + l ≤ i → D.M (.v i) = A.M (.v i) := fun i h1 h2 ↦ (d3.out i h1 h2).trans (bv i)
    have dV : VIn Z.N K A0 D lo n := h.toVIn.step (by omega) (by omega) hN d3.srt.stb (by rw [← bs]; exact d3.perm) dv
    refine go (ri := 0) (A := D.ret (k + 0)) (ls := [.f 0, .f4 76, .f 80]) e.hp w89 (by decide +kernel) hY rfl (hR3.ret _) hpc3 (rsL_ok hF) rsL_ap (rsL_al (A := D.ret (k + 0)) d1) ?_
    refine ⟨fun st3 hR4 _ hs4 ↦ ?_, trivial⟩
    generalize hC : Cells.next _ _ _ = C at hR4
    have cM : ∀ l, C.M l = D.M l := fun l ↦ by rw [← hC]; states; cells [Abs.ret]
    have h' : SC Z K E A0 C lo n g s q c := { h.toSS.of (B := C) hF hn (fun l h1 h2 h3 h4 ↦ (cM l).trans (dl l h1 h2 h3 (h4 0 (by decide)))) (fun r hr ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
          · rw [← hC]; states; cells [Abs.ret, d1, h.rsp]
          · rw [← hC]; states; cells [Abs.ret]; rw [d2 _ rfl, ← hB]; states; cells [Abs.ret]
          · rw [← hC]; states; cells [Abs.ret, h.r11]; exact (dl _ (w_ok hF rfl (by decide)) (by simp) (by simp) (by simp)).trans h.f32
          · rw [← hC]; states; cells [Abs.ret]; rw [d2 _ rfl, ← hB]; states; cells [Abs.ret]
          · rw [← hC]; states; cells [Abs.ret]; rw [d2 _ rfl, ← hB]; states; cells [Abs.ret]
          · rw [← hC]; states; cells [Abs.ret]; rw [d2 _ rfl, ← hB]; states; cells [Abs.ret]) (dV.same hN fun i _ ↦ cM _) fun i hi ↦ (cM _).trans (dv i (by omega) (.inl hi)) with
      lt := h.lt, f8 := (cM _).trans ((dl _ (w_ok hF rfl (by decide)) (by simp) (by simp) (by simp)).trans h.f8) }
    refine sorted_run e hP w h' (l := l) (by omega) (by omega) (by omega) (by rw [seg_congr fun i _ ↦ cM _]; exact d3.srt) ?_ hR4 hs4
    rw [← hC]; states; cells [Abs.ret, d12]; exact tr32 (by omega)

end

end ProverAsm.Bus.X64.Sort.DriftB
