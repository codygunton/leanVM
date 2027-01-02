module

public import ProverX64V3Clmul.Whir.FnWalk.Kit

/-!
# `FnWalk`: a division

- `divG`: a division of RDX:RAX, where RDX is zero, by a register, for values `N` and `D`: the ghosts `60` and `61` are the quotient and the remainder.
- `divV`: the same for the low half's value, whatever it is written as.
- `divFn`: the same by a constant `D`.
-/

namespace ProverX64V3Clmul.Whir.FnWalk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Whir.ChunkWalk (noH toNat_ofNat_of)

public section

variable [Host] {x : Fx} {L : Lay} {k : Nat} {A B : Cut2} {G : Nat → BitVec 64} {P P' : (Nat → BitVec 64) → DataMem → Prop} {g : Nat → BitVec 64}
  {st : MachineState} {tr : MachineState → (MachineState → Prop) → Prop} {code : List Directive}

/-- **A division of RDX:RAX**, whose low half has the value `N`. -/
theorem divV (hp : Placed code k) (hl : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (h : Ok L.F x) (hC : ConOk x L G)
    (hsA : Shape L [] [] A) (hsB : Shape L [] [] B) (hro : ∀ p ∈ L.ro, p.1 < 50) (hLN : L.N ≤ 50) (hBa : B.aliases = []) (hBb : B.bounds = [])
    (hi : B.i = A.i + 1) {r : Reg64} {sN sD : Sym} {N D : Nat} {b32 : Bool}
    (hdiv : code[A.i]? = some (divDir (if b32 then .W32 else .W64) r) ∧ edge L [] A B (afterDiv 60 61 A.S) = true ∧
      stFree (some 60) A.S = true ∧ stFree (some 61) A.S = true ∧ A.S.reg .rdx = some (.lit 0) ∧
      A.S.reg .rax = some sN ∧ A.S.reg r = some sD)
    (hD : 0 < D) (hD' : D < 2 ^ 64) (h32 : b32 = true → D < 2 ^ 32)
    (Pset : ∀ g d j v, 60 ≤ j → j ≤ 61 → P g d → P (setG g j v) d) (gN : ∀ g', (∀ i < 60, g' i = g i) → (low (if b32 then .W32 else .W64) (sN.eval (A.envAt k g' st.data))).toNat = N ∧ sD.eval (A.envAt k g' st.data) = BitVec.ofNat 64 D)
    (hP' : ∀ g d d', P g d → g 60 = BitVec.ofNat 64 (N / D) → g 61 = BitVec.ofNat 64 (N % D) →
      (∀ q, ¬ scratch x.m0 x.S q → d'.get? q = d.get? q) → P' g d')
    (hA : At2 k x.m0 L.F (x.Out L.F) noH A (PB x L.N G P) g st) :
    Eventually tr (fun st' ↦ ∃ g', At2 k x.m0 L.F (x.Out L.F) noH B (PB x L.N G P') g' st') st := by
  obtain ⟨hd, hok, f60, f61, rdx, rax, rr⟩ := hdiv
  have hrs : ∀ j, 60 ≤ j → ∀ p ∈ A.rs, p.1 ≠ j := fun j hj p hp ↦ by
    rw [hsA.rs] at hp
    simp only [List.append_nil, List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp only; omega
    · have := hro p hp; omega
  have hset : ∀ {g : Nat → BitVec 64} {d : MachineData} {j : Nat} {v : BitVec 64}, 60 ≤ j → j ≤ 61 → PB x L.N G P g d → PB x L.N G P (setG g j v) d :=
    fun {g d j v} hj hj' hP ↦ { hP with con := fun i h1 h2 ↦ (setG_ne (by omega)).trans (hP.con i h1 h2), p := Pset _ _ _ _ hj hj' hP.p }
  have h1 := hA.update (P := PB x L.N G P) (j := 60) (x := BitVec.ofNat 64 (N / D)) (by decide) (hrs 60 (by decide)) f60 (fun _ ↦ Iff.rfl)
    (hset (by decide) (by decide) hA.p)
  have h2 := h1.update (P := PB x L.N G P) (j := 61) (x := BitVec.ofNat 64 (N % D)) (by decide) (hrs 61 (by decide)) f61 (fun _ ↦ Iff.rfl)
    (hset (by decide) (by decide) h1.p)
  have g60 : setG (setG g 60 (BitVec.ofNat 64 (N / D))) 61 (BitVec.ofNat 64 (N % D)) 60 = BitVec.ofNat 64 (N / D) :=
    (setG_ne (show (60 : Nat) ≠ 61 by decide)).trans setG_eq
  have g61 : setG (setG g 60 (BitVec.ofNat 64 (N / D))) 61 (BitVec.ofNat 64 (N % D)) 61 = BitVec.ofNat 64 (N % D) := setG_eq
  obtain ⟨e25, e26⟩ := gN (setG (setG g 60 (BitVec.ofNat 64 (N / D))) 61 (BitVec.ofNat 64 (N % D))) fun i hi ↦
    (setG_ne (show i ≠ 61 by omega)).trans (setG_ne (show i ≠ 60 by omega))
  obtain ⟨d, pc⟩ := st
  have hpc : pc = Host.addrOf (k + A.i) := hA.pc
  subst hpc
  have vr : d.regs.get64 r = BitVec.ofNat 64 D := (h2.m.regs _ _ rr).trans e26
  have vx : d.regs.get64 .rdx = BitVec.ofNat 64 0 := h2.m.regs _ _ rdx
  have vlo : ∀ v : Nat, v < 2 ^ 32 → (low .W32 (BitVec.ofNat 64 v)).toNat = v := fun v hv ↦ by
    simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have vlow : (low (if b32 then .W32 else .W64) (d.regs.get64 r)).toNat = D := by
    rw [vr]
    cases b32 with
    | true => exact vlo _ (h32 rfl)
    | false => rw [ite_eq_right (by decide), low_W64]; exact toNat_ofNat_of hD'
  have vax : (low (if b32 then .W32 else .W64) (d.regs.get64 .rax)).toNat = N := by rw [h2.m.regs _ _ rax]; exact e25
  refine Eventually.thenR (fun s P h ↦ .single (hl s P h)) (step_divAcc (i := 60) (j := 61) (w := if b32 then .W32 else .W64) (by cases b32 <;> simp) (placed_infix hp hd) h2.m
    (by rw [vx]; cases b32 <;> rfl) (fun e ↦ by rw [e] at vlow; rw [← vlow] at hD; cases b32 <;> exact absurd hD (by decide)) ?_ ?_) fun st1 ⟨hpc1, hm1⟩ ↦ ?_
  · rw [udivW, vax, vlow]; exact g60
  · rw [umodW, vax, vlow]; exact g61
  · exact .done _ ⟨_, step h hC h2 hsA ⟨by simp, .nil⟩ hsB hm1 (by rw [hpc1, hi, Nat.add_assoc]) hok (by simp) (by simp) ⟨by simp, .nil⟩ (by simp [hBa])
      (by simp [hBb]) fun hsame ↦ hP' _ _ _ h2.p.p g60 g61 fun q hq ↦ hsame q hq (by rintro ⟨_, h, _⟩; cases h)⟩

theorem divG (hp : Placed code k) (hl : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (h : Ok L.F x) (hC : ConOk x L G)
    (hsA : Shape L [] [] A) (hsB : Shape L [] [] B) (hro : ∀ p ∈ L.ro, p.1 < 50) (hLN : L.N ≤ 50) (hBa : B.aliases = []) (hBb : B.bounds = [])
    (hi : B.i = A.i + 1) {r : Reg64} {sN sD : Sym} {N D : Nat} {b32 : Bool}
    (hdiv : code[A.i]? = some (divDir (if b32 then .W32 else .W64) r) ∧ edge L [] A B (afterDiv 60 61 A.S) = true ∧
      stFree (some 60) A.S = true ∧ stFree (some 61) A.S = true ∧ A.S.reg .rdx = some (.lit 0) ∧
      A.S.reg .rax = some (if b32 then .un .trunc .W32 sN else sN) ∧ A.S.reg r = some sD)
    (hD : 0 < D) (hD' : D < 2 ^ 64) (hN : N < 2 ^ 64) (h32 : b32 = true → D < 2 ^ 32 ∧ N < 2 ^ 32)
    (Pset : ∀ g d j v, 60 ≤ j → P g d → P (setG g j v) d) (gN : ∀ g', (∀ i < 60, g' i = g i) → sN.eval (A.envAt k g' st.data) = BitVec.ofNat 64 N ∧ sD.eval (A.envAt k g' st.data) = BitVec.ofNat 64 D)
    (hP' : ∀ g d d', P g d → g 60 = BitVec.ofNat 64 (N / D) → g 61 = BitVec.ofNat 64 (N % D) →
      (∀ q, ¬ scratch x.m0 x.S q → d'.get? q = d.get? q) → P' g d')
    (hA : At2 k x.m0 L.F (x.Out L.F) noH A (PB x L.N G P) g st) :
    Eventually tr (fun st' ↦ ∃ g', At2 k x.m0 L.F (x.Out L.F) noH B (PB x L.N G P') g' st') st := by
  obtain ⟨hd, hok, f60, f61, rdx, rax, rr⟩ := hdiv
  refine divV hp hl h hC hsA hsB hro hLN hBa hBb hi ⟨hd, hok, f60, f61, rdx, rax, rr⟩ hD hD' (fun e ↦ (h32 e).1) (fun g d j v hj _ ↦ Pset g d j v hj) (fun g' hg ↦ ⟨?_, (gN g' hg).2⟩) hP' hA
  cases b32 with
  | true =>
    show (low .W32 (UnOp.apply .trunc .W32 (sN.eval _))).toNat = _
    rw [(gN g' hg).1]
    have := (h32 rfl).2
    simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  | false => rw [ite_eq_right (by decide), ite_eq_right (by decide), (gN g' hg).1, low_W64]; exact toNat_ofNat_of hN

theorem divFn (hp : Placed code k) (hl : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (h : Ok L.F x) (hC : ConOk x L G)
    (hsA : Shape L [] [] A) (hsB : Shape L [] [] B) (hro : ∀ p ∈ L.ro, p.1 < 50) (hLN : L.N ≤ 50) (hBa : B.aliases = []) (hBb : B.bounds = [])
    (hi : B.i = A.i + 1) {r : Reg64} {iN N D : Nat} (hiN : iN < 60) {b32 : Bool}
    (hdiv : code[A.i]? = some (divDir (if b32 then .W32 else .W64) r) ∧ edge L [] A B (afterDiv 60 61 A.S) = true ∧
      stFree (some 60) A.S = true ∧ stFree (some 61) A.S = true ∧ A.S.reg .rdx = some (.lit 0) ∧
      A.S.reg .rax = some (if b32 then .un .trunc .W32 (.var iN) else .var iN) ∧ A.S.reg r = some (.lit D))
    (hD : 0 < D) (hD' : D < 2 ^ 64) (hN : N < 2 ^ 64) (h32 : b32 = true → D < 2 ^ 32 ∧ N < 2 ^ 32)
    (Pset : ∀ g d j v, 60 ≤ j → P g d → P (setG g j v) d) (gN : g iN = BitVec.ofNat 64 N)
    (hP' : ∀ g d d', P g d → g 60 = BitVec.ofNat 64 (N / D) → g 61 = BitVec.ofNat 64 (N % D) →
      (∀ q, ¬ scratch x.m0 x.S q → d'.get? q = d.get? q) → P' g d')
    (hA : At2 k x.m0 L.F (x.Out L.F) noH A (PB x L.N G P) g st) :
    Eventually tr (fun st' ↦ ∃ g', At2 k x.m0 L.F (x.Out L.F) noH B (PB x L.N G P') g' st') st :=
  divG hp hl h hC hsA hsB hro hLN hBa hBb hi (sN := .var iN) (sD := .lit D) hdiv hD hD' hN h32 Pset (fun _ e ↦ ⟨(e iN hiN).trans gN, rfl⟩) hP' hA

end

end ProverX64V3Clmul.Whir.FnWalk
