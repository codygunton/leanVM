module

public import ProverAsm.Whir.Rec.OpenFirst.Order.Facts
public import ProverAsm.Whir.Rec.OpenFirst.Order.Edges
import all ProverAsm.Whir.Rec.OpenFirst.Order.Checks
import ProverAsm.Heavy

/-!
# The opened leaves are made unique: `dedup`

The code drops every number that equals the one before it, as `Groups/Dedup.lean` says. Each theorem goes from a cut to the next ones.
-/

namespace ProverAsm.Whir.Rec.OpenFirst.Order

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverX64V3Clmul.Whir.Open.Groups (Cx F79 F261 F210 FI FIns FPrev FPut F237 FD F139 F158 F177 F186 F189 F110 Base pn bl elt_eval p_lt put1 after after0 wrote1 read1 has_lt AtC)
open ProverX64V3Clmul.Whir.Open
open ProverAsm.Runtime hiding setAt setAt_ne byteOf
open ProverAsm.Commit.X64.Rows (setAt Kept)
open ProverX64V3Clmul.KeccakGkr.RowsSums hiding Cx
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option Elab.async false

public section

section
variable [Host] {x : Fx} {v : Cx} {k : Nat} {g : Nat → BitVec 64} {st st' : MachineState} {F G : Nat → Nat} {i w a : Nat}

/-- Three less. -/
theorem nv_neg3 {E : Env} {a : Sym} {m : Nat} (ha : a.eval E = BitVec.ofNat 64 m) (hc : 3 ≤ m) : (Sym.bin .add .W64 (.lit 18446744073709551613) a).eval E = BitVec.ofNat 64 (m - 3) := by
  have h := nv_neg (c := 3) ha hc (by decide) (by decide)
  rw [← h]
  show BinOp.apply .add .W64 _ _ = BinOp.apply .add .W64 _ _
  rw [ProverX64V3Clmul.Whir.ChunkWalk.add64, ProverX64V3Clmul.Whir.ChunkWalk.add64, BitVec.add_comm]
  rfl

/-- The parity that the code tests: of the numbers from the last one kept on. -/
theorem odd_eval {g : Nat → BitVec 64} {E : Env} {n i : Nat} (hE : E.vars = g) (h2 : g 2 = BitVec.ofNat 64 n) (h21 : g 21 = BitVec.ofNat 64 i) (h0 : 0 < i) (hi : i ≤ n) :
    (SBool.cmp .eq .W8 (.bin .and .W8 (.bin .sub .W32 (.var 2) (.bin .add .W64 (.var 21) (.lit 18446744073709551615))) (.lit 1)) (.lit 0)).eval E = decide ((n - i) % 2 = 1) := by
  have h1 : (Sym.bin .add .W64 (.var 21) (.lit 18446744073709551615)).eval E = BitVec.ofNat 64 (i - 1) := nv_neg (c := 1) (gv h21 hE) (by omega) (by decide) (by decide)
  rw [nv_odd (nv_sub32 (gv h2 hE) h1), decide_eq_decide]
  omega

/-- **The scan for two equal neighbours.** -/
theorem s7069 (hp : Placed code k) (hv : Here x v) (hn : v.n < 2 ^ 60) (h : HAt x k c7069 v.new (F139 v i F) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtC x k v c7069 (F139 v (i + 1) F) st' ∨ AtC x k v c7109 (F177 v i (i + 1) F F) st' ∨ AtC x k v c7087 (F158 v i F) st' ∨
      ∃ w, AtC x k v c7102 (F110 v w F F) st') st := by
  have f := h.p
  have h1 := f.lt; have h0 := f.kept.pos
  have m0 := read1 (A := c7069) (k := k) (g := g) (st := st) (r := 2) (o := 0) rfl f.g25 (by omega : 8 * (i - 1) + 0 = 8 * (i - 1)) f.has (by omega)
  have m8 := read1 (A := c7069) (k := k) (g := g) (st := st) (r := 2) (o := 8) rfl f.g25 (by omega : 8 * (i - 1) + 8 = 8 * i) f.has (by omega)
  have q1 := nv_eq m8 m0 (has_lt f.has h1) (has_lt f.has (by omega))
  have g2 : (Sym.var 2).eval (c7069.envAt k g st.data) = BitVec.ofNat 64 v.n := gv f.g2
  have i1 : (Sym.bin .add .W64 (.var 21) (.lit 1)).eval (c7069.envAt k g st.data) = BitVec.ofNat 64 (i + 1) := nv_add (gv f.g21) (nv_lit 1)
  have im : (Sym.bin .add .W64 (.var 21) (.lit 18446744073709551615)).eval (c7069.envAt k g st.data) = BitVec.ofNat 64 (i - 1) := nv_neg (c := 1) (gv f.g21) (by omega) (by decide) (by decide)
  have q2 := nv_not (nv_lt i1 g2 (by omega) (by omega))
  have q3 := odd_eval (E := c7069.envAt k g st.data) rfl f.g2 f.g21 h0 (by omega)
  have q5 := nv_not (nv_eq g2 i1 (by omega) (by omega))
  have skip : F i = F (i - 1) → Kept F i (i + 1) v.n F := fun e ↦ f.kept.skip h1 e
  refine h.at2.walk hp w7069 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' hl ↦ .done _ ?_, fun st' hl ↦ .done _ ?_, fun st' hl ↦ .done _ ?_, fun st' hl ↦ .done _ ?_, fun st' hl ↦ .done _ ?_, fun st' hl ↦ .done _ ?_, trivial⟩
  · have e := isT q1 hl.2.1.2.1
    have e2 := isT q2 hl.2.1.1
    exact .inr (.inr (.inr ⟨i, _, h.to hv.ok (F110.good hv _ _ _) hv.F hl c7069a fun hp hs ↦
      { g2 := f.g2, g3 := f.g3, g5 := f.g5, g18 := f.g18, g19 := f.g19, srt := f.srt, kept := by have := skip e; rwa [show i + 1 = v.n by omega] at this,
        has := after0 hs (Nat.le_refl _) f.has, g21 := f.g21 }⟩))
  · have e := isT q1 hl.2.1.2.2.2.1
    have e2 := isF q2 hl.2.1.2.2.1
    have e3 := isT q3 hl.2.1.2.1
    exact .inr (.inl ⟨_, h.to hv.ok (F177.good hv _ _ _ _) hv.F hl c7069b fun hp hs ↦
      { g2 := f.g2, g3 := f.g3, g5 := f.g5, g18 := f.g18, g19 := f.g19, srt := f.srt, kept := skip e, has := after0 hs (Nat.le_refl _) f.has, lt := by omega, even := by omega, g21 := f.g21,
        g22 := i1, g25 := f.g25, g26 := gp8 f.g19 i1 }⟩)
  · exfalso
    have e2 := isF q2 hl.2.1.2.2.1
    have e3 := isT q3 hl.2.1.2.1
    have n3 : (Sym.bin .add .W64 (.lit 18446744073709551613) (.var 2)).eval (c7069.envAt k g st.data) = BitVec.ofNat 64 (v.n - 3) := nv_neg3 g2 (by omega)
    have e4 := not_not.mp (isF (nv_not (nv_eq n3 im (by omega) (by omega))) hl.2.1.1)
    omega
  · have e := isT q1 hl.2.1.2.2.1
    have e2 := isF q2 hl.2.1.2.1
    have e3 := isF q3 hl.2.1.1
    exact .inr (.inr (.inl ⟨_, h.to hv.ok (F158.good hv _ _) hv.F hl c7069d fun hp hs ↦
      { g2 := f.g2, g3 := f.g3, g5 := f.g5, g18 := f.g18, g19 := f.g19, srt := f.srt, kept := skip e, has := after0 hs (Nat.le_refl _) f.has, lt := by omega, odd := by omega, g21 := f.g21,
        g22 := i1, g25 := f.g25, g31 := im, g32 := nv_neg3 g2 (by omega) }⟩))
  · have e := isF q1 hl.2.1.2.1
    have e2 := isT q5 hl.2.1.1
    exact .inl ⟨_, h.to hv.ok (F139.good hv _ _) hv.F hl c7069e fun hp hs ↦
      { g2 := f.g2, g3 := f.g3, g5 := f.g5, g18 := f.g18, g19 := f.g19, srt := f.srt, kept := f.kept.scan h1 e, has := after0 hs (Nat.le_refl _) f.has, lt := by omega, g21 := i1,
        g25 := by have := gq (E := c7069.envAt k g st.data) (n := 8) f.g25; rwa [show 8 * (i - 1) + 8 = 8 * (i + 1 - 1) by omega] at this }⟩
  · have e := isF q1 hl.2.1.2.1
    have e2 := not_not.mp (isF q5 hl.2.1.1)
    exact .inr (.inr (.inr ⟨v.n, _, h.to hv.ok (F110.good hv _ _ _) hv.F hl c7069f fun hp hs ↦
      { g2 := f.g2, g3 := f.g3, g5 := f.g5, g18 := f.g18, g19 := f.g19, srt := f.srt, kept := by have := f.kept.scan h1 e; rwa [show i + 1 = v.n by omega] at this,
        has := after0 hs (Nat.le_refl _) f.has, g21 := g2 }⟩))

/-- **One number, if the rest is odd.** -/
theorem s7087 (hp : Placed code k) (hv : Here x v) (hn : v.n < 2 ^ 60) (h : HAt x k c7087 v.new (F158 v i F) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ w G, AtC x k v c7109 (F177 v w (i + 2) F G) st') ∨ ∃ w G, AtC x k v c7102 (F110 v w F G) st') st := by
  have f := h.p
  have h1 := f.lt; have h0 := f.kept.pos; have h3 := f.odd
  have m0 := read1 (A := c7087) (k := k) (g := g) (st := st) (r := 2) (o := 0) rfl f.g25 (by omega : 8 * (i - 1) + 0 = 8 * (i - 1)) f.has (by omega)
  have m16 := read1 (A := c7087) (k := k) (g := g) (st := st) (r := 2) (o := 16) rfl f.g25 (by omega : 8 * (i - 1) + 16 = 8 * (i + 1)) f.has (by omega)
  have q1 := nv_eq m16 m0 (has_lt f.has h1) (has_lt f.has (by omega))
  have q2 := nv_not (nv_eq (E := c7087.envAt k g st.data) (nv_neg3 (gv f.g2) (by omega)) (gv f.g31) (by omega) (by omega))
  have i2 : j158.eval (c7087.envAt k g st.data) = BitVec.ofNat 64 (i + 2) := by rw [Nat.add_comm]; exact nv_add (nv_lit 2) (gv f.g21)
  have i1 : (Sym.bin .add .W64 (.var 21) (.lit 1)).eval (c7087.envAt k g st.data) = BitVec.ofNat 64 (i + 1) := nv_add (gv f.g21) (nv_lit 1)
  have skip : F (i + 1) = F (i - 1) → Kept F i (i + 2) v.n F := fun e ↦ f.kept.skip h1 e
  have push : F (i + 1) ≠ F (i - 1) → Kept F (i + 1) (i + 2) v.n (setAt F i (F (i + 1))) := fun e ↦ f.kept.push h1 e
  have hw : ∀ {S : SState} {st' : MachineState}, Match (c7087.envAt k g st.data) S st'.data → (∀ t < 8, findWrite 2 (8 + t) S.mem = some (.load 2 16 8, t)) →
      Same x v.new st.data.dmem st'.data.dmem (InLim (c7087.envAt k g st.data) [(2, 8, 16)]) → Has v.n (setAt F i (F (i + 1))) v.p st'.data := fun {S st'} hm hf hs ↦ by
    refine after (env := c7087.envAt k g st.data) h.hp (r := 2) (lo := 8) (hi := 16) (sz := 24) (j := i - 1) (w := i) (m := 1) rfl f.g25 hs (by omega) (by omega) (by decide) (by omega) (Nat.le_refl _)
      (by decide) (by omega) (fun j hj hn ↦ by rw [setAt_ne _ _ (by omega)]; exact f.has j hj) fun j hj ↦ ?_
    obtain rfl : j = 0 := by omega
    rw [Nat.add_zero, setAt_self]
    exact wrote1 (v := v) (j := i - 1) hm rfl f.g25 (by omega) (by decide) hf m16 (has_lt f.has h1)
  have a25 : (Sym.bin .add .W64 (.var 25) (.lit 8)).eval (c7087.envAt k g st.data) = at8 v.p (i + 1 - 1) := by
    have := gq (E := c7087.envAt k g st.data) (n := 8) f.g25; rwa [show 8 * (i - 1) + 8 = 8 * (i + 1 - 1) by omega] at this
  refine h.at2.walk hp w7087 ⟨trivial, trivial, trivial, trivial, trivial⟩ ⟨fun st' hl ↦ .done _ ?_, fun st' hl ↦ .done _ ?_, fun st' hl ↦ .done _ ?_, fun st' hl ↦ .done _ ?_, trivial⟩
  · have e := isT q1 hl.2.1.2.1
    have e2 := isT q2 hl.2.1.1
    exact .inl ⟨i, F, _, h.to hv.ok (F177.good hv _ _ _ _) hv.F hl c7087a fun hp hs ↦
      { g2 := f.g2, g3 := f.g3, g5 := f.g5, g18 := f.g18, g19 := f.g19, srt := f.srt, kept := skip e, has := after0 hs (Nat.le_refl _) f.has, lt := by omega, even := by omega, g21 := f.g21,
        g22 := i2, g25 := f.g25, g26 := gp8 f.g19 i2 }⟩
  · have e := isT q1 hl.2.1.2.1
    have e2 := not_not.mp (isF q2 hl.2.1.1)
    exact .inr ⟨i, F, _, h.to hv.ok (F110.good hv _ _ _) hv.F hl c7087b fun hp hs ↦
      { g2 := f.g2, g3 := f.g3, g5 := f.g5, g18 := f.g18, g19 := f.g19, srt := f.srt, kept := by have := skip e; rwa [show i + 2 = v.n by omega] at this,
        has := after0 hs (Nat.le_refl _) f.has, g21 := f.g21 }⟩
  · have e := isF q1 hl.2.1.2.1
    have e2 := isT q2 hl.2.1.1
    exact .inl ⟨i + 1, _, _, h.to hv.ok (F177.good hv _ _ _ _) hv.F hl c7087c fun hp hs ↦
      { g2 := f.g2, g3 := f.g3, g5 := f.g5, g18 := f.g18, g19 := f.g19, srt := f.srt, kept := push e, has := hw hl.1 f7087 hs, lt := by omega, even := by omega, g21 := i1,
        g22 := i2, g25 := a25, g26 := gp8 f.g19 i2 }⟩
  · have e := isF q1 hl.2.1.2.1
    have e2 := not_not.mp (isF q2 hl.2.1.1)
    exact .inr ⟨i + 1, _, _, h.to hv.ok (F110.good hv _ _ _) hv.F hl c7087d fun hp hs ↦
      { g2 := f.g2, g3 := f.g3, g5 := f.g5, g18 := f.g18, g19 := f.g19, srt := f.srt, kept := by have := push e; rwa [show i + 2 = v.n by omega] at this,
        has := hw hl.1 f7087 hs, g21 := i1 }⟩

/-- RCX two numbers later, and its test. -/
theorem next2 {A : Cut2} (hn : v.n < 2 ^ 60) (h2 : g 2 = BitVec.ofNat 64 v.n) (h22 : g 22 = BitVec.ofNat 64 a) (ha : a + 2 ≤ v.n) :
    j22.eval (A.envAt k g st.data) = BitVec.ofNat 64 (a + 2) ∧ (SBool.cmp .eq .W64 (.var 2) j22).eval (A.envAt k g st.data) = decide (v.n = a + 2) := by
  have h : j22.eval (A.envAt k g st.data) = BitVec.ofNat 64 (a + 2) := by rw [Nat.add_comm]; exact nv_add (nv_lit 2) (gv h22)
  exact ⟨h, nv_eq (gv h2) h (by omega) (by omega)⟩

/-- **A pair**: its first number is another one than the last one kept, or its second one, or none. -/
theorem s7109 (hp : Placed code k) (hv : Here x v) (hn : v.n < 2 ^ 60) (h : HAt x k c7109 v.new (F177 v w a F G) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtC x k v c7117 (F186 v 0 w a F G) st' ∨ AtC x k v c7102 (F110 v w F G) st' ∨ AtC x k v c7109 (F177 v w (a + 2) F G) st' ∨
      AtC x k v c7123 (F186 v 1 w a F G) st') st := by
  have f := h.p
  have h1 := f.lt; have h0 := f.kept.pos; have h3 := f.even; have h4 := f.kept.le
  have m0 := read1 (A := c7109) (k := k) (g := g) (st := st) (r := 2) (o := 0) rfl f.g25 (by omega : 8 * (w - 1) + 0 = 8 * (w - 1)) f.has (by omega)
  have n0 := read1 (A := c7109) (k := k) (g := g) (st := st) (r := 3) (o := 0) rfl f.g26 (by omega : 8 * a + 0 = 8 * a) f.has (by omega)
  have n8 := read1 (A := c7109) (k := k) (g := g) (st := st) (r := 3) (o := 8) rfl f.g26 (by omega : 8 * a + 8 = 8 * (a + 1)) f.has (by omega)
  have q1 := nv_not (nv_eq n0 m0 (has_lt f.has (by omega)) (has_lt f.has (by omega)))
  have q2 := nv_eq n8 m0 (has_lt f.has (by omega)) (has_lt f.has (by omega))
  rw [f.kept.rest a (Nat.le_refl _)] at n0 q1
  rw [f.kept.rest (a + 1) (by omega)] at n8 q2
  obtain ⟨i2, q3⟩ := next2 (A := c7109) (k := k) (st := st) hn f.g2 f.g22 h1
  have a25 : (Sym.bin .add .W64 (.var 25) (.lit 8)).eval (c7109.envAt k g st.data) = at8 v.p w := by
    have := gq (E := c7109.envAt k g st.data) (n := 8) f.g25; rwa [show 8 * (w - 1) + 8 = 8 * w by omega] at this
  refine h.at2.walk hp w7109 ⟨trivial, trivial, trivial, trivial, trivial⟩ ⟨fun st' hl ↦ .done _ ?_, fun st' hl ↦ .done _ ?_, fun st' hl ↦ .done _ ?_, fun st' hl ↦ .done _ ?_, trivial⟩
  · have e := isT q1 hl.2.1.1
    exact .inl ⟨_, h.to hv.ok (F186.good hv _ _ _ _ _) hv.F hl c7109a fun hp hs ↦
      { g2 := f.g2, g3 := f.g3, g5 := f.g5, g18 := f.g18, g19 := f.g19, srt := f.srt, kept := f.kept, has := after0 hs (Nat.le_refl _) f.has, lt := h1, even := h3, b1 := by decide, g21 := f.g21,
        g22 := f.g22, g25 := a25, g28 := n0, ne := e }⟩
  · have e := not_not.mp (isF q1 hl.2.1.2.2.1)
    have e2 := isT q2 hl.2.1.2.1
    have e3 := isT q3 hl.2.1.1
    exact .inr (.inl ⟨_, h.to hv.ok (F110.good hv _ _ _) hv.F hl c7109b fun hp hs ↦
      { g2 := f.g2, g3 := f.g3, g5 := f.g5, g18 := f.g18, g19 := f.g19, srt := f.srt, kept := by have := (f.kept.skip (by omega) e).skip (by omega) e2; rwa [show a + 1 + 1 = v.n by omega] at this,
        has := after0 hs (Nat.le_refl _) f.has, g21 := f.g21 }⟩)
  · have e := not_not.mp (isF q1 hl.2.1.2.2.1)
    have e2 := isT q2 hl.2.1.2.1
    have e3 := isF q3 hl.2.1.1
    exact .inr (.inr (.inl ⟨_, h.to hv.ok (F177.good hv _ _ _ _) hv.F hl c7109c fun hp hs ↦
      { g2 := f.g2, g3 := f.g3, g5 := f.g5, g18 := f.g18, g19 := f.g19, srt := f.srt, kept := (f.kept.skip (by omega) e).skip (by omega) e2,
        has := after0 hs (Nat.le_refl _) f.has, lt := by omega, even := by omega, g21 := f.g21, g22 := i2, g25 := f.g25, g26 := gp8 f.g19 i2 }⟩))
  · have e := not_not.mp (isF q1 hl.2.1.2.1)
    have e2 := isF q2 hl.2.1.1
    exact .inr (.inr (.inr ⟨_, h.to hv.ok (F192.good hv _ _ _ _ _) hv.F hl c7109d fun hp hs ↦
      { g2 := f.g2, g3 := f.g3, g5 := f.g5, g18 := f.g18, g19 := f.g19, srt := f.srt, kept := f.kept.skip (by omega) e, has := after0 hs (Nat.le_refl _) f.has, lt := h1, even := h3, b1 := Nat.le_refl _,
        g21 := f.g21, g22 := f.g22, g25 := a25, g28 := n8, ne := e2 }⟩))

/-- The first number of a pair goes to the next place. -/
theorem s7117 (hp : Placed code k) (hv : Here x v) (h : HAt x k c7117 v.new (F186 v 0 w a F G) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtC x k v c7120 (F189 v (w + 1) a F (setAt G w (F a))) st') st := by
  have f := h.p
  have h1 := f.lt; have h4 : w ≤ a + 0 := f.kept.le
  have i1 : (Sym.bin .add .W64 (.var 21) (.lit 1)).eval (c7117.envAt k g st.data) = BitVec.ofNat 64 (w + 1) := nv_add (gv f.g21) (nv_lit 1)
  have hF : F (a + 0) < 2 ^ 64 := by rw [← f.kept.rest (a + 0) (Nat.le_refl _)]; exact has_lt f.has (by omega)
  refine h.at2.walk hp w7117 ⟨trivial, trivial⟩ ⟨fun st' hl ↦ .done _ ?_, trivial⟩
  exact ⟨_, h.to hv.ok (F189.good hv _ _ _ _) hv.F hl c7117a fun hp hs ↦
    { g2 := f.g2, g3 := f.g3, g5 := f.g5, g18 := f.g18, g19 := f.g19, srt := f.srt, kept := f.kept.push (by omega) f.ne,
      has := put1 h hl.1 (r := 2) rfl f.g25 (by omega) hs f7117 (gv f.g28) hF f.has, lt := h1, even := f.even, g21 := i1, g22 := f.g22, g25 := f.g25,
      g26 := by
        have := pv_add (elt_eval (E := c7117.envAt k g st.data) f.g19 f.g22) (nv_lit 8)
        rwa [show 8 * a + 8 = 8 * (a + 1) by omega] at this }⟩

/-- The second number of a pair after the first one went to its place. -/
theorem s7120 (hp : Placed code k) (hv : Here x v) (hn : v.n < 2 ^ 60) (h : HAt x k c7120 v.new (F189 v w a F G) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtC x k v c7102 (F110 v w F G) st' ∨ AtC x k v c7109 (F177 v w (a + 2) F G) st' ∨ AtC x k v c7123 (F186 v 1 w a F G) st') st := by
  have f := h.p
  have h1 := f.lt; have h0 := f.kept.pos; have h3 := f.even; have h4 := f.kept.le
  have m0 := read1 (A := c7120) (k := k) (g := g) (st := st) (r := 2) (o := 0) rfl f.g25 (by omega : 8 * (w - 1) + 0 = 8 * (w - 1)) f.has (by omega)
  have n0 := read1 (A := c7120) (k := k) (g := g) (st := st) (r := 3) (o := 0) rfl f.g26 (by omega : 8 * (a + 1) + 0 = 8 * (a + 1)) f.has (by omega)
  have q2 := nv_eq n0 m0 (has_lt f.has (by omega)) (has_lt f.has (by omega))
  rw [f.kept.rest (a + 1) (Nat.le_refl _)] at n0 q2
  obtain ⟨i2, q3⟩ := next2 (A := c7120) (k := k) (st := st) hn f.g2 f.g22 h1
  have a25 : (Sym.bin .add .W64 (.var 25) (.lit 8)).eval (c7120.envAt k g st.data) = at8 v.p w := by
    have := gq (E := c7120.envAt k g st.data) (n := 8) f.g25; rwa [show 8 * (w - 1) + 8 = 8 * w by omega] at this
  refine h.at2.walk hp w7120 ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st' hl ↦ .done _ ?_, fun st' hl ↦ .done _ ?_, fun st' hl ↦ .done _ ?_, trivial⟩
  · have e2 := isT q2 hl.2.1.2.1
    have e3 := isT q3 hl.2.1.1
    exact .inl ⟨_, h.to hv.ok (F110.good hv _ _ _) hv.F hl c7120a fun hp hs ↦
      { g2 := f.g2, g3 := f.g3, g5 := f.g5, g18 := f.g18, g19 := f.g19, srt := f.srt, kept := by have := f.kept.skip (by omega) e2; rwa [show a + 1 + 1 = v.n by omega] at this,
        has := after0 hs (Nat.le_refl _) f.has, g21 := f.g21 }⟩
  · have e2 := isT q2 hl.2.1.2.1
    have e3 := isF q3 hl.2.1.1
    exact .inr (.inl ⟨_, h.to hv.ok (F177.good hv _ _ _ _) hv.F hl c7120b fun hp hs ↦
      { g2 := f.g2, g3 := f.g3, g5 := f.g5, g18 := f.g18, g19 := f.g19, srt := f.srt, kept := f.kept.skip (by omega) e2,
        has := after0 hs (Nat.le_refl _) f.has, lt := by omega, even := by omega, g21 := f.g21, g22 := i2, g25 := f.g25, g26 := gp8 f.g19 i2 }⟩)
  · have e2 := isF q2 hl.2.1.1
    exact .inr (.inr ⟨_, h.to hv.ok (F192.good hv _ _ _ _ _) hv.F hl c7120c fun hp hs ↦
      { g2 := f.g2, g3 := f.g3, g5 := f.g5, g18 := f.g18, g19 := f.g19, srt := f.srt, kept := f.kept, has := after0 hs (Nat.le_refl _) f.has, lt := h1, even := h3, b1 := Nat.le_refl _,
        g21 := f.g21, g22 := f.g22, g25 := a25, g28 := n0, ne := e2 }⟩)

/-- The second number of a pair goes to the next place. -/
theorem s7123 (hp : Placed code k) (hv : Here x v) (hn : v.n < 2 ^ 60) (h : HAt x k c7123 v.new (F186 v 1 w a F G) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtC x k v c7102 (F110 v (w + 1) F (setAt G w (F (a + 1)))) st' ∨ AtC x k v c7109 (F177 v (w + 1) (a + 2) F (setAt G w (F (a + 1)))) st') st := by
  have f := h.p
  have h1 := f.lt; have h3 := f.even; have h4 := f.kept.le
  have i1 : (Sym.bin .add .W64 (.var 21) (.lit 1)).eval (c7123.envAt k g st.data) = BitVec.ofNat 64 (w + 1) := nv_add (gv f.g21) (nv_lit 1)
  have hF : F (a + 1) < 2 ^ 64 := by rw [← f.kept.rest (a + 1) (Nat.le_refl _)]; exact has_lt f.has (by omega)
  obtain ⟨i2, q3⟩ := next2 (A := c7123) (k := k) (st := st) hn f.g2 f.g22 h1
  refine h.at2.walk hp w7123 ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ .done _ ?_, fun st' hl ↦ .done _ ?_, trivial⟩
  · have e3 := isT q3 hl.2.1.1
    exact .inl ⟨_, h.to hv.ok (F110.good hv _ _ _) hv.F hl c7123a fun hp hs ↦
      { g2 := f.g2, g3 := f.g3, g5 := f.g5, g18 := f.g18, g19 := f.g19, srt := f.srt, kept := by have := f.kept.push (by omega) f.ne; rwa [show a + 1 + 1 = v.n by omega] at this,
        has := put1 h hl.1 (r := 2) rfl f.g25 (by omega) hs f7123 (gv f.g28) hF f.has, g21 := i1 }⟩
  · have e3 := isF q3 hl.2.1.1
    exact .inr ⟨_, h.to hv.ok (F177.good hv _ _ _ _) hv.F hl c7123b fun hp hs ↦
      { g2 := f.g2, g3 := f.g3, g5 := f.g5, g18 := f.g18, g19 := f.g19, srt := f.srt, kept := f.kept.push (by omega) f.ne,
        has := put1 h hl.1 (r := 2) rfl f.g25 (by omega) hs f7123 (gv f.g28) hF f.has, lt := by omega, even := by omega, g21 := i1, g22 := i2, g25 := f.g25, g26 := gp8 f.g19 i2 }⟩

end

end


end ProverAsm.Whir.Rec.OpenFirst.Order
