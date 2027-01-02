module

public import ProverX64V3Clmul.Whir.Project.Mem
public import ProverX64V3Clmul.Whir.Kernels.Num

/-!
# The walk of a claim that allocates: a cut stated anew, and a division

- `HAt.recut`: at the same place, a cut with other regions, or with other words for the same values. `recutOk` checks what does not change.
- `HAt.div`: a division of RDX:RAX, where RDX is zero.
-/

namespace ProverX64V3Clmul.Whir.Project.Walk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Whir.ChunkWalk (toNat_ofNat_of)

@[expose] public section

/-- A word over the ghosts and the frame's base. -/
def simple : Sym → Bool
  | .var _ | .lit _ | .label _ => true
  | .ptr r _ => Nat.beq r 0
  | .bin _ _ a b => simple a && simple b
  | .un _ _ a => simple a
  | _ => false

/-- **What does not change** between two cuts of one place, but the registers `xr` and the words `xw` (region and offset). -/
def recutOk (A B : Cut2) (xr : List Nat) (xw : List (Nat × Nat)) : Bool :=
  Nat.beq B.i A.i && (B.regs.all fun p ↦ decide (p.1.idx ∈ xr) || (simple p.2 && A.S.reg p.1 == some p.2)) &&
    (B.vregs.all fun p ↦ p.2.all simple && A.S.vreg p.1 == some p.2) &&
    (B.words.all fun w ↦ decide ((w.r, w.off) ∈ xw) || (simple w.v && decide (A.rs[w.r]? = B.rs[w.r]?) && decide (w.r < B.rs.length) &&
      A.words.any fun u ↦ Nat.beq u.r w.r && Nat.beq u.off w.off && Nat.beq u.n w.n && u.v == w.v)) &&
    B.labels.all fun p ↦ A.labels.lookup p.1 == some p.2 && decide (A.rs[p.2]? = B.rs[p.2]?) && decide (p.2 < B.rs.length)

end

public section

theorem simple_eval [Kraken.Labels] {e e' : Env} (hv : e.vars = e'.vars) (hb : e.base 0 = e'.base 0) : ∀ s : Sym, simple s = true → s.eval e = s.eval e'
  | .var i, _ => congrFun hv i
  | .lit _, _ | .label _, _ => rfl
  | .ptr r o, h => by
    obtain rfl : r = 0 := Nat.eq_of_beq_eq_true h
    show e.base 0 + _ = e'.base 0 + _
    rw [hb]
  | .bin op w a b, h => by
    simp only [simple, Bool.and_eq_true] at h
    simp only [Sym.eval, simple_eval hv hb a h.1, simple_eval hv hb b h.2]
  | .un op w a, h => by
    simp only [Sym.eval, simple_eval hv hb a h]
  | .reg _, h | .load _ _ _, h | .loadx _ _ _ _, h | .retAddr, h | .vreg _ _, h | .tern _ _ _ _ _, h | .ite _ _ _, h => by cases h

section
variable [Host] {x : Fx} {k : Nat} {A B : Cut2} {new : List (BitVec 64 × Nat)} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

theorem rs_base {A : Cut2} {d : MachineData} {r : Nat} {p : Nat × Nat} (h : A.rs[r]? = some p) : (A.envAt k g d).base r = g p.1 :=
  Env.base_eq (show (A.regions g)[r]? = some (_, p.2) by rw [Cut.regions_get, h]; rfl)

/-- **The word that a cut knows**, in memory. -/
theorem HAt.word (h : HAt x k A new P g st) {w : Write} (hw : w ∈ A.words) : ∀ i < w.n,
    st.data.dmem.get? ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)) = some (NativeRustcX64.Sym.byteOf (w.v.eval (A.envAt k g st.data)) i) :=
  h.at2.m.known w hw

/-- **The value of a register** that a cut knows. -/
theorem HAt.reg (h : HAt x k A new P g st) {r : Reg64} {v : Sym} (hr : A.S.reg r = some v) : st.data.regs.get64 r = v.eval (A.envAt k g st.data) := h.at2.m.regs r v hr

theorem HAt.recut (h : HAt x k A new P g st) (hx : Ok x) (xr : List Nat) (xw : List (Nat × Nat)) (hok : recutOk A B xr xw = true) (hR : Regs x B new g) (ha : AliasOk k B g st.data)
    (hr : ∀ p ∈ B.regs, p.1.idx ∈ xr → st.data.regs.get64 p.1 = p.2.eval (B.envAt k g st.data))
    (hw : ∀ w ∈ B.words, (w.r, w.off) ∈ xw → ∀ i < w.n, st.data.dmem.get? ((B.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (NativeRustcX64.Sym.byteOf (w.v.eval (B.envAt k g st.data)) i)) (hP : P' g st.data) : HAt x k B new P' g st := by
  simp only [recutOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, List.any_eq_true] at hok
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hok
  have h1 := Nat.eq_of_beq_eq_true h1
  have base : ∀ {r : Nat}, A.rs[r]? = B.rs[r]? → r < B.rs.length → (A.envAt k g st.data).base r = (B.envAt k g st.data).base r := fun {r} e hl ↦ by
    have := List.getElem?_eq_getElem hl
    rw [rs_base this, rs_base (e.trans this)]
  have b0 : (A.envAt k g st.data).base 0 = (B.envAt k g st.data).base 0 := by rw [rs_base h.regs.fr, rs_base hR.fr]
  have ev : ∀ {s : Sym}, simple s = true → s.eval (A.envAt k g st.data) = s.eval (B.envAt k g st.data) := fun {s} hs ↦ simple_eval (e := A.envAt k g st.data) (e' := B.envAt k g st.data) rfl b0 s hs
  have hfr := h.at2.frame
  refine .start hx h.at2.fixed h.hp hR (by rw [h1]; exact h.at2.pc) (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun w hw' ↦ ?_) (fun p hp ↦ ?_) ha (hfr.mono fun q hq ↦ ?_) hP
  · obtain ⟨h6, h7⟩ := h3 p hp
    intro j hj
    have h8 := h.at2.m.vregs _ _ h7 j hj
    rw [h8]
    by_cases hl : j < p.2.length
    · refine ev ?_
      rw [vlaneAt, List.getD_eq_getElem _ _ hl]
      exact h6 _ (List.getElem_mem hl)
    · rw [vlaneAt, List.getD_eq_default _ _ (by omega)]; rfl
  · rcases h2 p hp with h6 | ⟨h6, h7⟩
    · exact hr p hp h6
    · rw [h.reg h7]; exact ev h6
  · rcases h4 w hw' with h6 | ⟨⟨⟨h6, h7⟩, h8⟩, u, hu, h9⟩
    · exact hw w hw' h6
    · intro i hi
      obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := h9
      have e1 := Nat.eq_of_beq_eq_true e1
      have e2 := Nat.eq_of_beq_eq_true e2
      have e3 := Nat.eq_of_beq_eq_true e3
      have := h.word hu i (by omega)
      rw [e1, e2, e4, base h7 h8, ev h6] at this
      exact this
  · obtain ⟨⟨h6, h7⟩, h8⟩ := h5 p hp
    obtain ⟨l, r⟩ := p
    rw [← base h7 h8]
    exact h.at2.m.labels l r h6
  · rcases hq with hq | hq | hq | hq
    · rw [h.regs.dirty] at hq
      rcases inLim_append.mp (show InLim (A.envAt k g st.data) ([(0, 0, x.F)] ++ []) q from by simpa using hq) with hq | ⟨_, h, _⟩
      · exact .inl (h.limF hx hq).1
      · cases h
    · exact hq.elim
    · exact .inr hq
    · refine .inr fun h' ↦ ?_
      have hm : (x.m0.dmem.get? q).isSome := by
        rcases h' with h' | h'
        · have h1 := (hx.scrR q).1 (hx.fr h')
          have h2 := hx.rsp
          obtain ⟨o, ho, rfl⟩ := addr_of_range (b := rspOf x.m0 - BitVec.ofNat 64 x.S1) (n := x.S1 + 8) (a := q) (by rw [ChunkWalk.toNat_sub h2.1]; exact h1.1)
            (by rw [ChunkWalk.toNat_sub h2.1]; omega)
          exact hx.stk.2.2 o ho
        · exact hx.rdMap q h'
      have hq : x.m0.dmem.get? q = none := by simpa [Unm] using hq
      rw [hq] at hm; cases hm

/-- **A division** of RDX:RAX, where RDX is zero, by a register: the ghosts `i` and `j` are the quotient and the remainder. -/
theorem HAt.div (h : HAt x k A new P g st) (hx : Ok x) {code : List Directive} (hp : Placed code k) {i j N D : Nat} (hi : 18 ≤ i) (hj : 18 ≤ j) (hij : i ≠ j) {b32 : Bool} {r : Reg64}
    {a d : Sym} (hdiv : code[A.i]? = some (divDir (if b32 then .W32 else .W64) r) ∧ edgeC x.F [] A B (afterDiv i j A.S) = true ∧ stFree (some i) A.S = true ∧ stFree (some j) A.S = true ∧
      A.S.reg .rdx = some (.lit 0) ∧ A.S.reg .rax = some (if b32 then .un .trunc .W32 a else a) ∧ A.S.reg r = some d ∧ B.i = A.i + 1 ∧ A.rs.all (fun p ↦ p.1 != i && p.1 != j) = true)
    (ha : a.eval (A.envAt k g st.data) = BitVec.ofNat 64 N) (hd : d.eval (A.envAt k g st.data) = BitVec.ofNat 64 D) (hD : 0 < D) (hD' : D < 2 ^ 64) (hN : N < 2 ^ 64)
    (h32 : b32 = true → D < 2 ^ 32 ∧ N < 2 ^ 32) (hG : Good x k B new P')
    (hP : ∀ d' : MachineData, Hp x new d' → Same x new st.data.dmem d'.dmem (fun _ ↦ False) → P' (setG (setG g i (BitVec.ofNat 64 (N / D))) j (BitVec.ofNat 64 (N % D))) d') :
    Eventually (x.c.tr (new ++ x.old)) (fun st' ↦ HAt x k B new P' (setG (setG g i (BitVec.ofNat 64 (N / D))) j (BitVec.ofNat 64 (N % D))) st') st := by
  obtain ⟨hc, hok, f1, f2, rdx, rax, rr, hBi, hrs⟩ := hdiv
  simp only [List.all_eq_true, Bool.and_eq_true, bne_iff_ne] at hrs
  have hr1 : ∀ p ∈ A.rs, p.1 ≠ i := fun p hp ↦ (hrs p hp).1
  have hr2 : ∀ p ∈ A.rs, p.1 ≠ j := fun p hp ↦ (hrs p hp).2
  have h1 := h.at2.update (P := fun _ _ ↦ True) (j := i) (x := BitVec.ofNat 64 (N / D)) hi hr1 f1 (fun _ ↦ Iff.rfl) trivial
  have h2 := h1.update (P := fun _ _ ↦ True) (j := j) (x := BitVec.ofNat 64 (N % D)) hj hr2 f2 (fun _ ↦ Iff.rfl) trivial
  have eR : A.regions (setG (setG g i (BitVec.ofNat 64 (N / D))) j (BitVec.ofNat 64 (N % D))) = A.regions g := by rw [regions_setG hr2, regions_setG hr1]
  have hR : Regs x A new (setG (setG g i (BitVec.ofNat 64 (N / D))) j (BitVec.ofNat 64 (N % D))) :=
    { h.regs with
      bound := by rw [eR]; exact h.regs.bound
      get := by rw [eR]; exact h.regs.get
      sep := by rw [eR]; exact h.regs.sep }
  have h3 : HAt x k A new (fun _ _ ↦ True) (setG (setG g i (BitVec.ofNat 64 (N / D))) j (BitVec.ofNat 64 (N % D))) st := ⟨h2, h.hp, hR, trivial⟩
  generalize hg : setG (setG g i (BitVec.ofNat 64 (N / D))) j (BitVec.ofNat 64 (N % D)) = g' at *
  have gi : g' i = BitVec.ofNat 64 (N / D) := by rw [← hg]; exact (setG_ne hij).trans setG_eq
  have gj : g' j = BitVec.ofNat 64 (N % D) := by rw [← hg]; exact setG_eq
  have vr : st.data.regs.get64 r = BitVec.ofNat 64 D := (h.reg rr).trans hd
  have vx : st.data.regs.get64 .rdx = BitVec.ofNat 64 0 := h.reg rdx
  have va := h.reg rax
  obtain ⟨m, pc⟩ := st
  have hpc : pc = Host.addrOf (k + A.i) := h.at2.pc
  subst hpc
  simp only at vr vx va
  have vlo : ∀ v : Nat, v < 2 ^ 32 → (low .W32 (BitVec.ofNat 64 v)).toNat = v := fun v hv ↦ by
    simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have vlow : (low (if b32 then .W32 else .W64) (m.regs.get64 r)).toNat = D := by
    rw [vr]
    cases b32 with
    | true => exact vlo _ (h32 rfl).1
    | false => rw [ite_eq_right (by decide), low_W64]; exact toNat_ofNat_of hD'
  have vax : (low (if b32 then .W32 else .W64) (m.regs.get64 .rax)).toNat = N := by
    cases b32 with
    | true =>
      rw [va]
      show (low .W32 (UnOp.apply .trunc .W32 (a.eval _))).toNat = _
      rw [ha]
      have := (h32 rfl).2
      simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
    | false => rw [va, ite_eq_right (by decide), ite_eq_right (by decide), low_W64, ha]; exact toNat_ofNat_of hN
  refine Eventually.thenR (fun _ _ h ↦ .single (.inl (step1Acc_iff.mp h))) (step_divAcc (i := i) (j := j) (w := if b32 then .W32 else .W64) (by cases b32 <;> simp) (placed_infix hp hc) h3.at2.m
    (by rw [vx]; cases b32 <;> rfl) (fun e ↦ by rw [e] at vlow; rw [← vlow] at hD; cases b32 <;> exact absurd hD (by decide)) ?_ ?_) fun st1 ⟨hpc1, hm1⟩ ↦ ?_
  · rw [udivW, vax, vlow]; exact gi
  · rw [umodW, vax, vlow]; exact gj
  · have hl : (⟨[], afterDiv i j A.S, .at B.i⟩ : Leaf).Holds (A.envAt k g' m) k st1 := ⟨hm1, trivial, by show st1.pc = _; rw [hpc1, hBi, Nat.add_assoc]⟩
    exact .done _ (h3.to hx hG rfl hl hok fun hp hs ↦ hP _ hp fun q hq hn ↦ hs q hq (by rintro ⟨_, h, _⟩; cases h))

end

end

end ProverX64V3Clmul.Whir.Project.Walk
