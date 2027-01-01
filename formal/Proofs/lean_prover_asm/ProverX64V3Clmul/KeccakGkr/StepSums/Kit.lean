module

public import ProverX64V3Clmul.KeccakGkr.StepSums.Cuts
public import ProverX64V3Clmul.KeccakGkr.StepSums.Job
public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Cuts
public import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.Cfg.Acc
public import Elf.X64.Sym.Cfg.Got
public import ProverAsm.Runtime.ClaimIn
public import ProverAsm.Runtime.X64.CallRule

/-!
# `step_sums`' sums trampoline: what every step of its proof uses

- `Ctx`, `Ok`: a claim of the job and what it finds at the trampoline's entry; `Ctx.Rd`, `Ctx.Wr` the bytes that it may read and write.
- `Base`: the ghosts of the job's words, and memory as at the entry but on the claim's stack and in the buffer; `Base.read`: the bytes that the
  job reads are as at the entry.
- `Ok.regions`, `Ok.cutIn`: a cut's regions are the frame, bytes that the job reads, or its own region `11`.
- `edge`, `callE`: the two rules of the proof's steps, `At2.nextFO` and `At2.callR` for these cuts.
-/

namespace ProverX64V3Clmul.KeccakGkr.StepSums

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.KeccakGkr.Prove
open ProverAsm.Statement.Commit (UsizeAt)

@[expose] public section

/-- A claim `c` of the job of `y`, entered at `m0` with `S` bytes of stack, `Sf` for its callees. -/
structure Ctx where
  y : Layout
  c : Claim
  m0 : MachineData
  S : Nat
  Sf : Nat

/-- No heap part. -/
def noH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ ↦ False

variable [Kraken.Labels]

/-- The bytes that a claim reads: the job's, and `memset`'s GOT slot. -/
def RdG (y : Layout) (q : BitVec 64) : Prop := Reads y q ∨ InRange (gotAddr "memset") 8 q

namespace Ctx

omit [Kraken.Labels] in
/-- The buffer's bytes. -/
def Buf (x : Ctx) (q : BitVec 64) : Prop := InRange x.y.buf (24 * x.y.N) q

/-- The bytes the claim may read. -/
def Rd (x : Ctx) (q : BitVec 64) : Prop := RdG x.y q ∨ regionsW x.y.reg x.y.tasks x.c q ∨ scratchRet x.m0 x.S q

omit [Kraken.Labels] in
/-- The bytes the claim may write. -/
def Wr (x : Ctx) (q : BitVec 64) : Prop := regionsW x.y.reg x.y.tasks x.c q ∨ scratchRet x.m0 x.S q

omit [Kraken.Labels] in
/-- The outer memory of the cuts: the buffer, and the callees' stack. -/
def Out (L : Lay) (x : Ctx) (q : BitVec 64) : Prop :=
  x.Buf q ∨ ((rspOf x.m0).toNat - x.S ≤ q.toNat ∧ q.toNat + fsz L < (rspOf x.m0).toNat)

end Ctx

/-- **What the claim finds at the trampoline's entry.** -/
structure Ok (L : Lay) (x : Ctx) : Prop where
  hL : L = L1 ∨ L = L2
  K : x.y.K = L.K
  st : x.c.start < x.c.stop
  le : x.c.stop ≤ x.y.tasks
  rdi : reg x.m0 .rdi = x.y.e
  rsi : (reg x.m0 .rsi).toNat = x.c.start
  rdx : (reg x.m0 .rdx).toNat = x.c.stop
  stk : StackOk x.m0 x.S
  room : fsz L + x.Sf ≤ x.S
  df : CallRule x.m0
  env : JobEnv x.y x.m0.dmem
  rdM : ∀ q, RdG x.y q → (x.m0.dmem.get? q).isSome
  bufM : Mapped x.m0.dmem x.y.buf (24 * x.y.N)
  bufN : NoWrap x.y.buf (24 * x.y.N)
  sep : ∀ q, x.Buf q → ¬ RdG x.y q
  off : ∀ q, scratchRet x.m0 x.S q → ¬ RdG x.y q ∧ ¬ x.Buf q
  got : WordAt x.m0.dmem (gotAddr "memset") 8 (Kraken.label! "memset").toBitVec.toNat
  gotN : NoWrap (gotAddr "memset") 8

/-- **The ghosts of the job's words**, and memory as at the entry but on the claim's stack and in the buffer. -/
structure Base (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  df : d.df = false
  g18 : g 18 = gotAddr "memset"
  g19 : g 19 = addrOf permLabel
  g20 : g 20 = x.y.pr
  g21 : g 21 = x.y.view
  g22 : g 22 = x.y.fr
  g23 : g 23 = x.y.f
  g24 : g 24 = x.y.gv
  g25 : g 25 = x.y.fv
  g26 : g 26 = x.y.np
  g30 : g 30 = x.y.buf
  g31 : g 31 = BitVec.ofNat 64 512
  g32 : g 32 = BitVec.ofNat 64 x.y.n
  g33 : g 33 = x.y.cp
  g34 : g 34 = BitVec.ofNat 64 x.y.committed.size
  g35 : g 35 = x.y.gp
  g36 : g 36 = BitVec.ofNat 64 x.y.gs.length
  g37 : g 37 = x.y.fp
  g38 : g 38 = BitVec.ofNat 64 x.y.gs.length
  fr : SameOutside x.m0.dmem d.dmem fun q ↦ scratch x.m0 x.S q ∨ x.Buf q

end

public section

variable [Kraken.Labels] {L : Lay} {x : Ctx}

omit [Kraken.Labels] in
/-- The two layouts' numbers. -/
theorem lay_nums (h : L = L1 ∨ L = L2) :
    (L.K = 1 ∨ L.K = 2) ∧ L.d = 16 * (L.K - 1) ∧ L.xsz = 1512 * L.K + 24 := by rcases h with rfl | rfl <;> decide

theorem Ok.rsp (h : Ok L x) : x.S ≤ (rspOf x.m0).toNat ∧ (rspOf x.m0).toNat + 8 ≤ 2 ^ 64 := ⟨h.stk.1, h.stk.2.1⟩

theorem Ok.scr (h : Ok L x) (q : BitVec 64) :
    scratch x.m0 x.S q ↔ (rspOf x.m0).toNat - x.S ≤ q.toNat ∧ q.toNat < (rspOf x.m0).toNat := KeccakGkr.scratch_iff h.rsp.1

theorem Ok.scrR (h : Ok L x) (q : BitVec 64) :
    scratchRet x.m0 x.S q ↔ (rspOf x.m0).toNat - x.S ≤ q.toNat ∧ q.toNat < (rspOf x.m0).toNat + 8 :=
  KeccakGkr.scratchRet_iff h.rsp.1 h.rsp.2

/-- The frame's base. -/
theorem Ok.fb (h : Ok L x) {g : Nat → BitVec 64} (hf : Fixed x.m0 (fsz L) g) : (g 17).toNat + fsz L = (rspOf x.m0).toNat := by
  have hb := congrArg BitVec.toNat hf.base
  have hr := h.room; have h1 := h.rsp
  have hd : fsz L < 2 ^ 64 := by have := (rspOf x.m0).isLt; omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd] at hb
  have := (g 17).isLt
  omega

/-- The rule at a call from the frame's base. -/
theorem Ok.rule (h : Ok L x) {g : Nat → BitVec 64} (hf : Fixed x.m0 (fsz L) g) {m : MachineData} (hr : rspOf m = g 17) (hd : m.df = false) : CallRule m := by
  have h1 := h.fb hf
  have h2 := h.df.align
  have h3 : fsz L % 16 = 0 := by rcases h.hL with rfl | rfl <;> rfl
  exact .of (by rw [hr]; omega) hd

theorem Base.read {g : Nat → BitVec 64} {d : MachineData} (h : Ok L x) (hB : Base x g d) {q : BitVec 64} (hq : RdG x.y q) :
    d.dmem.get? q = x.m0.dmem.get? q :=
  hB.fr q fun hn ↦ hn.elim (fun hs ↦ (h.off q (LibcWitness.scratch_scratchRet hs)).1 hq) fun hb ↦ h.sep q hb hq

omit [Kraken.Labels] in
/-- Two ranges with no common byte are apart. -/
theorem apart_of {a b : BitVec 64} {n m : Nat} (hn : 0 < n) (hm : 0 < m)
    (h : ∀ i < n, ∀ j < m, a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j) : Apart a n b m := by
  refine Classical.byContradiction fun hc ↦ ?_
  obtain ⟨q, h1, h2⟩ := common_of_not_apart hn hm hc
  obtain ⟨i, hi, e1⟩ := addr_of_range h1.1 h1.2
  obtain ⟨j, hj, e2⟩ := addr_of_range h2.1 h2.2
  exact h i hi j hj (e1.symm.trans e2)

omit [Kraken.Labels] in
theorem toNat_off {a : BitVec 64} {n i : Nat} (h : NoWrap a n) (hi : i < n) : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
  unfold NoWrap at h
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega), Nat.mod_eq_of_lt (by omega)]

omit [Kraken.Labels] in
theorem rsB_eq : rsB L = [(17, fsz L + 8), (5, 8), (20, 16), (21, 24), (22, 8), (23, 40), (24, 24), (25, 24), (26, 8), (18, 8), (19, 512)] := rfl

/-- The objects of the read-only regions of every cut: bytes that the job reads, not wrapping around. -/
theorem Ok.ro (h : Ok L x) {g : Nat → BitVec 64} {d : MachineData} (hf : Fixed x.m0 (fsz L) g) (hB : Base x g d) {r j n : Nat}
    (hr0 : 0 < r) (hr : (rsB L)[r]? = some (j, n)) : NoWrap (g j) n ∧ 0 < n ∧ ∀ i < n, RdG x.y (g j + BitVec.ofNat 64 i) := by
  have hE := h.env
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := hE.nw
  have g5 : g 5 = x.y.e := (hf.regs .rdi).trans h.rdi
  have hlt : r < 11 := by have := (List.getElem?_eq_some_iff.mp hr).1; rw [rsB_eq] at this; exact this
  rw [rsB_eq] at hr
  have key : ∀ {a : BitVec 64} {n : Nat}, NoWrap a n → 0 < n → (∀ q, InRange a n q → RdG x.y q) → NoWrap a n ∧ 0 < n ∧
      ∀ i < n, RdG x.y (a + BitVec.ofNat 64 i) := fun h1 h2 h3 ↦
    ⟨h1, h2, fun i hi ↦ h3 _ (inRange_ofNat hi (by unfold NoWrap at h1; omega))⟩
  interval_cases r <;> simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr <;>
    obtain ⟨rfl, rfl⟩ := hr
  · rw [g5]; exact key n1 (by decide) fun q hq ↦ .inl (.inl hq)
  · rw [hB.g20]; exact key n2 (by decide) fun q hq ↦ .inl (.inr (.inl hq))
  · rw [hB.g21]; exact key n3 (by decide) fun q hq ↦ .inl (.inr (.inr (.inr (.inr (.inl hq)))))
  · rw [hB.g22]; exact key n4 (by decide) fun q hq ↦ .inl (.inr (.inr (.inl hq)))
  · rw [hB.g23]; exact key n5 (by decide) fun q hq ↦ .inl (.inr (.inr (.inr (.inl hq))))
  · rw [hB.g24]; exact key n6 (by decide) fun q hq ↦ .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq)))))))
  · rw [hB.g25]; exact key n7 (by decide) fun q hq ↦ .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq))))))))))
  · rw [hB.g26]; exact key n8 (by decide) fun q hq ↦ .inl (.inr (.inr (.inr (.inr (.inr (.inl hq))))))
  · rw [hB.g18]; exact key h.gotN (by decide) fun q hq ↦ .inr hq
  · rw [hB.g19]
    exact key hE.perm.2.1 (by decide) fun q hq ↦
      .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq))))))))))))))

/-- **A cut's regions**: the frame, bytes that the job reads, or a region of its own. -/
theorem Ok.regions (h : Ok L x) {g : Nat → BitVec 64} {d : MachineData} (hf : Fixed x.m0 (fsz L) g) (hB : Base x g d) {A : Cut2}
    {ex : List (Nat × Nat)} (hrs : A.rs = rsB L ++ ex) {r : Nat} {b : BitVec 64} {n : Nat} (hb : (A.regions g)[r]? = some (b, n)) :
    (r = 0 ∧ b = g 17 ∧ n = fsz L + 8) ∨ (0 < r ∧ r < 11 ∧ NoWrap b n ∧ 0 < n ∧ ∀ i < n, RdG x.y (b + BitVec.ofNat 64 i)) ∨
      (11 ≤ r ∧ ∃ j, ex[r - 11]? = some (j, n) ∧ b = g j) := by
  rw [Cut.regions_get, hrs] at hb
  obtain ⟨⟨j, n'⟩, hq, he⟩ := Option.map_eq_some_iff.mp hb
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  by_cases hr : r < 11
  · rw [List.getElem?_append_left (by rw [rsB_eq]; exact hr)] at hq
    rcases Nat.eq_zero_or_pos r with rfl | h0
    · rw [rsB_eq] at hq
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hq
      obtain ⟨rfl, rfl⟩ := hq
      exact .inl ⟨rfl, rfl, rfl⟩
    · exact .inr (.inl ⟨h0, hr, h.ro hf hB h0 hq⟩)
  · rw [List.getElem?_append_right (by rw [rsB_eq]; exact Nat.le_of_not_lt hr)] at hq
    exact .inr (.inr ⟨by omega, j, hq, rfl⟩)

/-- A frame byte is one of the claim's stack. -/
theorem Ok.frameB (h : Ok L x) {g : Nat → BitVec 64} (hf : Fixed x.m0 (fsz L) g) {i : Nat} (hi : i < fsz L + 8) :
    scratchRet x.m0 x.S (g 17 + BitVec.ofNat 64 i) ∧ (g 17 + BitVec.ofNat 64 i).toNat = (g 17).toNat + i := by
  have hb := h.fb hf; have hr := h.room; have h1 := h.rsp
  have e := toNat_off (a := g 17) (n := fsz L + 8) (by unfold NoWrap; omega) hi
  exact ⟨(h.scrR _).2 (by rw [e]; omega), e⟩

/-- **A cut's regions are within what the claim may read and write.** -/
theorem Ok.cutIn (h : Ok L x) {g : Nat → BitVec 64} {d : MachineData} (hf : Fixed x.m0 (fsz L) g) (hB : Base x g d) {A : Cut2}
    {ex : List (Nat × Nat)} (hrs : A.rs = rsB L ++ ex) (hro : ∀ r, 0 < r → r < 11 → r ∈ A.ro)
    (hex : ∀ r j n, 11 ≤ r → ex[r - 11]? = some (j, n) → ∀ i < n, x.Rd (g j + BitVec.ofNat 64 i) ∧
      (r ∉ A.ro → x.Wr (g j + BitVec.ofNat 64 i))) : A.In x.Rd x.Wr g := by
  intro r b n hb i hi
  rcases h.regions hf hB hrs hb with ⟨rfl, rfl, rfl⟩ | ⟨h0, h11, -, -, hR⟩ | ⟨h11, j, hj, rfl⟩
  · have := (h.frameB hf hi).1
    exact ⟨.inr (.inr this), fun _ ↦ .inr this⟩
  · exact ⟨.inl (hR i hi), fun hn ↦ absurd (hro r h0 h11) hn⟩
  · exact hex r j n h11 hj i hi

theorem Ok.cutIn0 (h : Ok L x) {g : Nat → BitVec 64} {d : MachineData} (hf : Fixed x.m0 (fsz L) g) (hB : Base x g d) {A : Cut2}
    (hrs : A.rs = rsB L) (hro : A.ro = roB) : A.In x.Rd x.Wr g :=
  h.cutIn (ex := []) hf hB (by rw [hrs, List.append_nil]) (fun r h0 h1 ↦ by rw [hro]; interval_cases r <;> decide)
    fun r j n _ hn ↦ by simp at hn

/-- **A read-only region `11`, new at a cut.** -/
theorem Ok.freshRo (h : Ok L x) {g : Nat → BitVec 64} {d : MachineData} (hf : Fixed x.m0 (fsz L) g) (hB : Base x g d) {A : Cut2}
    {j n : Nat} (hrs : A.rs = rsB L ++ [(j, n)]) (hro : A.ro = roB ++ [11]) (hbo : A.born = []) (hn : 0 < n) (hw : NoWrap (g j) n)
    (hR : ∀ i < n, RdG x.y (g j + BitVec.ofNat 64 i)) : Fresh2 x.m0 d (x.Out L) A g 11 := by
  intro r hr b n' hb
  rcases h.regions hf hB hrs hb with ⟨rfl, -⟩ | ⟨-, h11, -⟩ | ⟨-, j', hj, rfl⟩
  · omega
  · omega
  · have hr11 : r = 11 := by
      have := (List.getElem?_eq_some_iff.mp hj).1
      simp at this; omega
    subst hr11
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hj
    obtain ⟨rfl, rfl⟩ := hj
    refine ⟨fun i hi ↦ by rw [hB.read h (hR i hi)]; exact h.rdM _ (hR i hi), hw, fun r2 b2 n2 hne hb2 hor ↦ ?_, fun _ i hi ho ↦ ?_,
      fun hm ↦ by rw [hbo] at hm; cases hm⟩
    · rcases h.regions hf hB hrs hb2 with ⟨rfl, rfl, rfl⟩ | ⟨h0, h1, -⟩ | ⟨h1, j2, hj2, -⟩
      · exact apart_of hn (by omega) fun i hi i' hi' e ↦ (h.off _ (h.frameB hf hi').1).1 (e ▸ hR i hi)
      · exact absurd hor (by rw [hro]; simp; interval_cases r2 <;> decide)
      · have := (List.getElem?_eq_some_iff.mp hj2).1
        simp at this; omega
    · rcases ho with ho | ⟨h1, h2⟩
      · exact h.sep _ ho (hR i hi)
      · exact (h.off _ ((h.scrR _).2 ⟨h1, by omega⟩)).1 (hR i hi)

/-! ## The two rules -/

omit [Kraken.Labels] in
theorem edge_lim {σ : List (Nat × Sym)} {A B : Cut2} {S : SState} {lim : List (Nat × Nat × Nat)}
    (h : edgeOkF 18 σ A B 11 S lim = true) : writesWithin S lim = true := by
  unfold edgeOkF at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.2

end

public section

variable [Host] {L : Lay} {x : Ctx} {k : Nat}

/-- The bytes of a range of the frame, below the saved return address. -/
theorem Ok.limF (h : Ok L x) {g : Nat → BitVec 64} {d : MachineData} (hf : Fixed x.m0 (fsz L) g) {A : Cut2} {ex : List (Nat × Nat)}
    (hrs : A.rs = rsB L ++ ex) {lo hi : Nat} (hh : hi ≤ fsz L) {a : BitVec 64} (ha : InLim (A.envAt k g d) [(0, lo, hi)] a) :
    scratch x.m0 x.S a := by
  obtain ⟨q, hq, b, sz, hr, h1, h2⟩ := ha
  rw [List.mem_singleton] at hq
  subst hq
  have e : (A.regions g)[0]? = some (g 17, fsz L + 8) := by rw [Cut.regions_get, hrs]; rfl
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (e.symm.trans hr))
  have hb := h.fb hf; have := h.room
  rw [h.scr]
  simp only at h1 h2
  omega

/-- **`Base` across a leaf** that writes only the claim's stack and the buffer. -/
theorem Base.step {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k x.m0 (fsz L) (x.Out L) noH A P g st) (hB : Base x g st.data) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true)
    (hl : ∀ a, InLim (A.envAt k g st.data) lim a → scratch x.m0 x.S a ∨ x.Buf a) (e : ∀ j, 18 ≤ j → j < 39 → g' j = g j) :
    Base x g' st'.data where
  df := hm.df.trans hB.df
  g18 := (e 18 (by decide) (by decide)).trans hB.g18
  g19 := (e 19 (by decide) (by decide)).trans hB.g19
  g20 := (e 20 (by decide) (by decide)).trans hB.g20
  g21 := (e 21 (by decide) (by decide)).trans hB.g21
  g22 := (e 22 (by decide) (by decide)).trans hB.g22
  g23 := (e 23 (by decide) (by decide)).trans hB.g23
  g24 := (e 24 (by decide) (by decide)).trans hB.g24
  g25 := (e 25 (by decide) (by decide)).trans hB.g25
  g26 := (e 26 (by decide) (by decide)).trans hB.g26
  g30 := (e 30 (by decide) (by decide)).trans hB.g30
  g31 := (e 31 (by decide) (by decide)).trans hB.g31
  g32 := (e 32 (by decide) (by decide)).trans hB.g32
  g33 := (e 33 (by decide) (by decide)).trans hB.g33
  g34 := (e 34 (by decide) (by decide)).trans hB.g34
  g35 := (e 35 (by decide) (by decide)).trans hB.g35
  g36 := (e 36 (by decide) (by decide)).trans hB.g36
  g37 := (e 37 (by decide) (by decide)).trans hB.g37
  g38 := (e 38 (by decide) (by decide)).trans hB.g38
  fr q hq := (hm.sameOutside_within hA.wf hw q fun ha ↦ hq (hl q ha)).trans (hB.fr q hq)

/-- **A leaf at a cut**, to a cut with the regions of all the cuts and at most one more: `At2.nextFO` for these cuts. -/
theorem edge {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k x.m0 (fsz L) (x.Out L) noH A P g st) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} {lim lim' : List (Nat × Nat × Nat)}
    (hok : edgeOkF 18 σ A B 11 S lim = true ∧ (A.dirty ++ lim').all (covered σ [] A B) = true)
    (hl : ∀ a, InLim (A.envAt k g st.data) lim a → InLim (A.envAt k g st.data) lim' a ∨ x.Buf a)
    (hfr : Fresh2 x.m0 st'.data (x.Out L) B (gOf σ (A.envAt k g st.data)) 11)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : B.bounds = []) (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k x.m0 (fsz L) (x.Out L) noH B P' (gOf σ (A.envAt k g st.data)) st' := by
  have hv : GOk σ [] (A.envAt k g st.data) (gOf σ (A.envAt k g st.data)) := fun _ _ ↦ rfl
  refine hA.nextFO hm hpc hok.1 hfr hal (fun q hq ↦ by rw [hbd] at hq; cases hq) (fun a ha ↦ ?_) hP
  rcases ha with ha | ha
  · rcases inLim_append.mp ha with h1 | h1
    · exact .inl (covered_all hv hok.2 (inLim_append.mpr (.inl h1)))
    · rcases hl a h1 with h2 | h2
      · exact .inl (covered_all hv hok.2 (inLim_append.mpr (.inr h2)))
      · exact .inr (.inr (.inl (.inl h2)))
  · exact ha.elim

/-- **What the trampoline takes of a callee**, `memset` or `fold_group`, called at `m1`: it writes `out`, the `1536` bytes at `o`, and its stack. -/
structure CallOut (Sf : Nat) (o : BitVec 64) (m1 m2 : MachineData) : Prop where
  fr : SameOutside m1.dmem m2.dmem fun q ↦ InRange o 1536 q ∨ scratch m1 Sf q
  saved : Saved m1 m2
  df : m2.df = false

/-- **The return of a call from the frame's base**: `At2.call_result` for these cuts, `B` a cut with the regions of all the cuts. -/
theorem callRes (h : Ok L x) {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState} (hA : At2 k x.m0 (fsz L) (x.Out L) noH A P g st) (hB : Base x g st.data)
    {ex : List (Nat × Nat)} (hrs : A.rs = rsB L ++ ex)
    (hex : ∀ r j n, 11 ≤ r → ex[r - 11]? = some (j, n) → ∀ i < n, RdG x.y (g j + BitVec.ofNat 64 i))
    {S : SState} (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat} {Qc : MachineData → MachineData → Prop}
    (hQ : ∀ m2, Qc st1.data m2 → CallOut x.Sf (g 17 + BitVec.ofNat 64 (128 + L.d)) st1.data m2) (hi : B.i = i) {σ : List (Nat × Sym)}
    (hok : callOk2 σ [] [] A B 11 S (limF L) (climOut L) [] = true ∧
      (A.dirty ++ limF L ++ climOut L).all (covered σ [] A B) = true ∧ S.reg .rsp = some (.ptr 0 0))
    (hBr : B.rs = rsB L) (hBa : B.aliases = []) (hBb : B.bounds = []) (e : ∀ j, 18 ≤ j → j < 39 → gOf σ (A.envAt k g st.data) j = g j)
    (hP : ∀ st2 : MachineState, Qc st1.data st2.data → Base x (gOf σ (A.envAt k g st.data)) st2.data →
      (∀ q, x.Buf q → st2.data.dmem.get? q = st.data.dmem.get? q) → P' (gOf σ (A.envAt k g st.data)) st2.data) {st2 : MachineState}
    (hpc2 : st2.pc = Host.addrOf (k + i)) (hsp2 : rspOf st2.data = rspOf st1.data + 8#64) (hq2 : Qc st1.data st2.data) :
    At2 k x.m0 (fsz L) (x.Out L) noH B P' (gOf σ (A.envAt k g st.data)) st2 := by
  have hf := hA.fixed
  have hfb := h.fb hf
  have hroom := h.room
  have hrsp := h.rsp
  have hK := lay_nums h.hL
  have hlim : writesWithin S (limF L) = true := by
    have := hok.1
    unfold callOk2 at this
    simp only [Bool.and_eq_true] at this
    exact this.1.1.1.1.2
  have hv : GOk σ [] (A.envAt k g st.data) (gOf σ (A.envAt k g st.data)) := fun _ _ ↦ rfl
  have hreg0 : (A.regions g)[0]? = some (g 17, fsz L + 8) := by rw [Cut.regions_get, hrs]; rfl
  have hr1 : rspOf st1.data = g 17 := by
    have := hm.regs .rsp _ hok.2.2
    show st1.data.regs.get64 .rsp = _
    rw [this]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (env := A.envAt k g st.data) hreg0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hscr1 : ∀ q, scratch st1.data x.Sf q → (rspOf x.m0).toNat - x.S ≤ q.toNat ∧ q.toNat + fsz L < (rspOf x.m0).toNat := fun q hq ↦ by
    rw [KeccakGkr.scratch_iff (by rw [hr1]; omega), hr1] at hq
    omega
  have ho : ∀ q, InRange (g 17 + BitVec.ofNat 64 (128 + L.d)) 1536 q → (g 17).toNat + (128 + L.d) ≤ q.toNat ∧
      q.toNat < (g 17).toNat + (1664 + L.d) := fun q hq ↦ by
    have e1 := (h.frameB hf (i := 128 + L.d) (by unfold fsz; omega)).2
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e1]; unfold fsz at hfb; omega), e1] at hq
    omega
  have hst1 : Base x g st1.data := hB.step hA hm hlim (fun a ha ↦ .inl (h.limF hf hrs (by unfold fsz; omega) ha)) fun _ _ _ ↦ rfl
  have hbuf1 : ∀ q, x.Buf q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
    hm.sameOutside_within hA.wf hlim q fun ha ↦
      (h.off q (LibcWitness.scratch_scratchRet (h.limF hf hrs (by unfold fsz; omega) ha))).2 hq
  refine At2.call_result (H' := noH) (P' := P') (Rc := fun q ↦ scratch st1.data x.Sf q) hA hm hi hok.1 hpc2 hsp2 hq2 fun st2 hq ↦ ?_
  have hc := hQ _ hq
  have eg : gC σ [] [] (A.envAt k g st.data) st2.data = gOf σ (A.envAt k g st.data) := funext fun _ ↦ rfl
  rw [eg]
  have hcl : ∀ q, InRange (g 17 + BitVec.ofNat 64 (128 + L.d)) 1536 q → InLim (A.envAt k g st.data) (climOut L) q := fun q hq ↦
    ⟨_, List.mem_singleton_self _, g 17, fsz L + 8, hreg0, (ho q hq).1, (ho q hq).2⟩
  have hOs : ∀ q, scratch st1.data x.Sf q → x.Out L q := fun q hq ↦ .inr (hscr1 q hq)
  have hbuf2 : ∀ q, x.Buf q → st2.data.dmem.get? q = st1.data.dmem.get? q := fun q hq ↦ hc.fr q fun hn ↦ by
    refine (h.off q ((h.scrR q).2 ?_)).2 hq
    rcases hn with hn | hn
    · have := ho q hn; unfold fsz at hfb hroom; omega
    · have := hscr1 q hn; omega
  have hB2 : Base x (gOf σ (A.envAt k g st.data)) st2.data := by
    refine { hst1 with
      df := hc.df
      g18 := (e 18 (by decide) (by decide)).trans hB.g18, g19 := (e 19 (by decide) (by decide)).trans hB.g19
      g20 := (e 20 (by decide) (by decide)).trans hB.g20, g21 := (e 21 (by decide) (by decide)).trans hB.g21
      g22 := (e 22 (by decide) (by decide)).trans hB.g22, g23 := (e 23 (by decide) (by decide)).trans hB.g23
      g24 := (e 24 (by decide) (by decide)).trans hB.g24, g25 := (e 25 (by decide) (by decide)).trans hB.g25
      g26 := (e 26 (by decide) (by decide)).trans hB.g26, g30 := (e 30 (by decide) (by decide)).trans hB.g30
      g31 := (e 31 (by decide) (by decide)).trans hB.g31, g32 := (e 32 (by decide) (by decide)).trans hB.g32
      g33 := (e 33 (by decide) (by decide)).trans hB.g33, g34 := (e 34 (by decide) (by decide)).trans hB.g34
      g35 := (e 35 (by decide) (by decide)).trans hB.g35, g36 := (e 36 (by decide) (by decide)).trans hB.g36
      g37 := (e 37 (by decide) (by decide)).trans hB.g37, g38 := (e 38 (by decide) (by decide)).trans hB.g38
      fr := fun q hq ↦ (hc.fr q fun hn ↦ hq (.inl ((h.scr q).2 ?_))).trans (hst1.fr q hq) }
    rcases hn with hn | hn
    · have := ho q hn; unfold fsz at hfb hroom; omega
    · have := hscr1 q hn; omega
  refine ⟨⟨hc.fr.mono fun q hq ↦ ?_, fun q hq ↦ .inl (hOs q hq), fun r b n hb i hi hs ↦ ?_, hc.saved.2, hc.saved.1⟩,
    fun c hc ↦ absurd hc List.not_mem_nil, fresh2_none (by rw [hBr]; exact Nat.le_refl _), (fun q hq ↦ by rw [hBa] at hq; cases hq),
    (fun q hq ↦ by rw [hBb] at hq; cases hq), fun a ha ↦ ?_, hP st2 hq hB2 fun q hq ↦ (hbuf2 q hq).trans (hbuf1 q hq)⟩
  · exact hq.elim (fun hq ↦ .inl (hcl q hq)) fun hq ↦ .inr (.inl hq)
  · have hs' := hscr1 _ hs
    rcases h.regions hf hB hrs hb with ⟨rfl, rfl, rfl⟩ | ⟨-, -, -, -, hR⟩ | ⟨h11, j, hj, rfl⟩
    · rw [(h.frameB hf hi).2] at hs'; omega
    · exact (h.off _ ((h.scrR _).2 ⟨hs'.1, by omega⟩)).1 (hR i hi)
    · exact (h.off _ ((h.scrR _).2 ⟨hs'.1, by omega⟩)).1 (hex r j n h11 hj i hi)
  · exact ha.elim (fun ha ↦ .inl (covered_all hv hok.2.1 ha)) fun ha ↦ ha.elim

/-- **A call from the frame's base**: `At2.callR` for these cuts, `B` a cut with the regions of all the cuts. -/
theorem callE {tr : MachineState → (MachineState → Prop) → Prop} (h : Ok L x) {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState} (hA : At2 k x.m0 (fsz L) (x.Out L) noH A P g st) (hB : Base x g st.data)
    {ex : List (Nat × Nat)} (hrs : A.rs = rsB L ++ ex)
    (hex : ∀ r j n, 11 ≤ r → ex[r - 11]? = some (j, n) → ∀ i < n, RdG x.y (g j + BitVec.ofNat 64 i))
    {S : SState} (hm : Match (A.envAt k g st.data) S st1.data) {l : Kraken.Label} {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i)) {Pc : MachineData → Prop} {Qc : MachineData → MachineData → Prop}
    (hspec : SpecR tr (Kraken.label! l) Pc Qc) (hPc : Pc st1.data)
    (hQ : ∀ m2, Qc st1.data m2 → CallOut x.Sf (g 17 + BitVec.ofNat 64 (128 + L.d)) st1.data m2) (hi : B.i = i) {σ : List (Nat × Sym)}
    (hok : callOk2 σ [] [] A B 11 S (limF L) (climOut L) [] = true ∧
      (A.dirty ++ limF L ++ climOut L).all (covered σ [] A B) = true ∧ S.reg .rsp = some (.ptr 0 0))
    (hBr : B.rs = rsB L) (hBa : B.aliases = []) (hBb : B.bounds = []) (e : ∀ j, 18 ≤ j → j < 39 → gOf σ (A.envAt k g st.data) j = g j)
    (hP : ∀ st2 : MachineState, Qc st1.data st2.data → Base x (gOf σ (A.envAt k g st.data)) st2.data →
      (∀ q, x.Buf q → st2.data.dmem.get? q = st.data.dmem.get? q) → P' (gOf σ (A.envAt k g st.data)) st2.data) :
    Eventually tr (fun st2 ↦ ∃ g', At2 k x.m0 (fsz L) (x.Out L) noH B P' g' st2) st1 :=
  call_leafR hpc hspec hPc fun _ hpc2 hsp2 hq ↦ .done _ ⟨_, callRes h hA hB hrs hex hm hQ hi hok hBr hBa hBb e hP hpc2 hsp2 hq⟩

end

end ProverX64V3Clmul.KeccakGkr.StepSums
