module

public import ProverX64V3Clmul.Whir.LigeroOpen.Groups
public import ProverX64V3Clmul.Whir.LigeroOpen.OnceCuts
import all ProverX64V3Clmul.Whir.LigeroOpen.OnceCuts
public import ProverX64V3Clmul.Whir.LigeroOpen.Order.Whole
public import ProverX64V3Clmul.Whir.LigeroOpen.Tree
public import ProverX64V3Clmul.Whir.Open.HeapWalk.Inner
public import ProverX64V3Clmul.Whir.Sorts.Contract
import ProverAsm.Heavy

/-!
# `LigeroWitness::open`: the queries, sorted and each once

`once_done`: from `c356`, where the local tree is there, to `c385`, or to a refused allocation. `c1077` and `c1112` go to `c1148` by the proofs in `Order/`, which take that code as a function of its own.
-/

namespace ProverX64V3Clmul.Whir.LigeroOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverAsm.Runtime hiding setAt byteOf
open ProverX64V3Clmul.Whir.LigeroWitnessOpen (code)
open ProverX64V3Clmul.KeccakGkr.RowsSums hiding Cx
open ProverX64V3Clmul.Whir.Open (Has Srt)
open ProverX64V3Clmul.Whir.Open.Groups (Cx F79 F261 F110 srt_of)
open ProverAsm.Commit.X64.Rows (Kept)
open ProverAsm.Statement.Commit (cutOf)
open ProverAsm.Statement.Keccak (FrameDf)
open ProverAsm.Model.Merkle

set_option Elab.async false

@[expose] public section

/-! ## The edges -/

def s356 : List (Nat × Sym) := [(43, .load 4 152 8), (50, .bin .mul .W64 (.var 2) (.lit 8))]

theorem e356 : callC 656 s356 [(.rax, 38)] c356 c368 w356.S2 [] [] = true := by decide +kernel
theorem r356 : w356.S2.reg .rsp = some (.ptr 0 0) ∧ w356.S2.reg .rdi = some (.bin .mul .W64 (.var 2) (.lit 8)) := by decide +kernel
theorem e368r : edgeC 656 [] c368 c1294 w368.S0 = true := by decide +kernel
theorem r1294 : w1294.S0.reg .rdi = some (.lit 8) := by decide +kernel
theorem e368 : callC 656 [] [] c368 c375 w368.S1 [] [] = true := by decide +kernel
theorem r368 : w368.S1.reg .rsp = some (.ptr 0 0) ∧ w368.S1.reg .rdi = some (.var 38) ∧ w368.S1.reg .rsi = some (.var 3) ∧ w368.S1.reg .rdx = some (.var 50) := by decide +kernel
theorem e375 : callC 656 [] [] c375 c1310 w375.S0 [] [] = true := by decide +kernel
theorem r375 : w375.S0.reg .rsp = some (.ptr 0 0) ∧ w375.S0.reg .rdi = some (.var 38) ∧ w375.S0.reg .rsi = some (.var 2) := by decide +kernel
theorem e375s : edgeC 656 [] c375 c1077 w375.S1 = true := by decide +kernel
theorem e375o : edgeC 656 [(39, .lit 1)] c375 c385 w375.S2 = true := by decide +kernel
theorem e1310 : edgeC 656 [] c1310 c1112 w1310.S0 = true := by decide +kernel
theorem e1148 : edgeC 656 [] c1148 c385 w1148.S0 = true := by decide +kernel

/-! ## The facts -/

/-- The blocks before the queries' copy. -/
def osT (v : Vw) (ob gp : BitVec 64) (gc : Nat) (lp : BitVec 64) : List Obj := v.locs lp ++ osG v ob gp gc

/-- The copy of the queries, with the numbers `F`. -/
def Vw.cpO (v : Vw) (qb : BitVec 64) (F : Nat → Nat) : Obj := .nums qb (8 * v.nq) v.nq F

structure F368 [Kraken.Labels] (v : Vw) (ob gp : BitVec 64) (gc : Nat) (lp : BitVec 64) (new : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Lo v ob gp gc lp g where
  g50 : g 50 = BitVec.ofNat 64 (8 * v.nq)
  blk : Blk (osT v ob gp gc lp) d.dmem
  got : Got (blks (osT v ob gp gc lp)) new (g 38) (8 * v.nq)

/-- The copy has the numbers `F`. -/
structure F375 [Kraken.Labels] (v : Vw) (ob gp : BitVec 64) (gc : Nat) (lp qb : BitVec 64) (F : Nat → Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Lo v ob gp gc lp g where
  g38 : g 38 = qb
  blk : Blk (v.cpO qb F :: osT v ob gp gc lp) d.dmem

/-- The numbers are sorted. -/
structure F1112 [Kraken.Labels] (v : Vw) (ob gp : BitVec 64) (gc : Nat) (lp qb : BitVec 64) (F : Nat → Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends F375 v ob gp gc lp qb F g d where
  srt : Srt v.q v.nq F
  n2 : 2 ≤ v.nq

/-- The word `w` stays from cut `A` on, where only the ghosts `ex` change: it is one of the frame or a GOT slot. -/
def wOk (ex : List Nat) (A : Cut2) (w : Write) : Bool :=
  A.words.contains w && w.n == 8 && ((w.r == 0 && Nat.ble (w.off + 8) 664) || (w.off == 0 && (w.r == 1 || w.r == 2 || w.r == 3))) && match w.v with | .var j => !ex.contains j | .label _ => true | .lit _ => true | _ => false

theorem w1148a : c1148.words.all (wOk [39] c1077) = true := by decide +kernel
theorem w1148b : c1148.words.all (wOk [39] c1112) = true := by decide +kernel

end

public section

local notation "Ev" => Eventually (step1 Host.exe)

theorem popcnt_pow : ∀ n < 57, (!CmpOp.apply .eq .W32 (UnOp.apply .popcnt .W64 (BitVec.ofNat 64 (2 ^ n))) (BitVec.ofNat 64 1)) = false := by decide +kernel

/-- The sorted queries, by the model of `CutTree::groups` without a cut. -/
theorem once_groups (v : Vw) : (⟨0, 0, fun _ _ ↦ default⟩ : CutTree).groups v.a.qs = v.once := by
  unfold CutTree.groups Vw.once
  simp

section
variable [Host] {x : Fx} {v : Vw} {ob gp lp qb : BitVec 64} {gc k : Nat} {F : Nat → Nat} {new : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState} (hv : Ok' x v)
include hv

theorem F368.good : Good x k c368 new (F368 v ob gp gc lp new) := fun _ _ h hp ↦ ⟨h.toGh.regs hv hp trivial trivial trivial .nil trivial, fun _ h ↦ absurd h List.not_mem_nil⟩
theorem F1294.good : Good x k c1294 new (fun g _ ↦ Gh v g) := fun _ _ h hp ↦ ⟨h.regs hv hp trivial trivial trivial .nil trivial, fun _ h ↦ absurd h List.not_mem_nil⟩
theorem F375.good : Good x k c375 new (F375 v ob gp gc lp qb F) := fun _ _ h hp ↦ ⟨h.toGh.regs hv hp trivial trivial trivial .nil trivial, fun _ h ↦ absurd h List.not_mem_nil⟩
theorem F1077.good : Good x k c1077 new (F375 v ob gp gc lp qb F) := fun _ _ h hp ↦ ⟨h.toGh.regs hv hp trivial trivial trivial .nil trivial, fun _ h ↦ absurd h List.not_mem_nil⟩
theorem F1310.good : Good x k c1310 new (F1112 v ob gp gc lp qb F) := fun _ _ h hp ↦ ⟨h.toGh.regs hv hp trivial trivial trivial .nil trivial, fun _ h ↦ absurd h List.not_mem_nil⟩
theorem F1112.good : Good x k c1112 new (F1112 v ob gp gc lp qb F) := fun _ _ h hp ↦ ⟨h.toGh.regs hv hp trivial trivial trivial .nil trivial, fun _ h ↦ absurd h List.not_mem_nil⟩
theorem F1148.good : Good x k c1148 new (F385 v ob gp gc lp qb) := fun _ _ h hp ↦ ⟨h.toGh.regs hv hp trivial trivial trivial .nil trivial, fun _ h ↦ absurd h List.not_mem_nil⟩
theorem F385.good : Good x k c385 new (F385 v ob gp gc lp qb) := fun _ _ h hp ↦ ⟨h.toGh.regs hv hp trivial trivial trivial .nil trivial, fun _ h ↦ absurd h List.not_mem_nil⟩

omit hv [Host] in
theorem Lo.same [Kraken.Labels] {g' : Nat → BitVec 64} (h : Lo v ob gp gc lp g) (hg : ∀ j : Nat, j < 38 ∨ j = 43 ∨ j = 44 ∨ j = 45 → g' j = g j) : Lo v ob gp gc lp g' where
  toGh := h.toGh.keep fun j hj ↦ hg j (.inl (by omega))
  g30 := (hg _ (by decide)).trans h.g30
  g32 := (hg _ (by decide)).trans h.g32
  g33 := (hg _ (by decide)).trans h.g33
  g34 := (hg _ (by decide)).trans h.g34
  g35 := (hg _ (by decide)).trans h.g35
  g45 := (hg _ (by decide)).trans h.g45
  g36 := (hg _ (by decide)).trans h.g36
  g37 := (hg _ (by decide)).trans h.g37
  g43 := (hg _ (by decide)).trans h.g43
  g44 := (hg _ (by decide)).trans h.g44

/-- **The buffer for the copy is asked for.** -/
theorem t356 (hp : Placed code k) (hT : Tr x v) {Sr : Nat} (hmal : MallocSpec x.rt Sr) (hSr : Sr + 656 ≤ x.S) (h : HAt x k c356 (blks (osT v ob gp gc lp)) (F356 v ob gp gc lp) g st) :
    Ev (fun st' ↦ ∃ new g', HAt x k c368 new (F368 v ob gp gc lp new) g' st') st := by
  have f := h.p
  have hnq := hv.sizes
  have h0 := hv.nq0
  have l43 : (Sym.load 4 152 8).eval (c356.envAt k g st.data) = BitVec.ofNat 64 (2 ^ v.a.N) := by
    refine (load_reg (A := c356) (b := g 4) (sz := 176) rfl).trans ?_
    rw [f.g4, ← hT.size.2]
    exact congrArg _ (Open.wordOf_congr fun i hi ↦ h.hp.read hv.ok (by rw [shift_add]; exact hv.w.2.2 _ (by show _ < 176; omega)))
  have q1 : (SBool.not (.cmp .eq .W32 (.un .popcnt .W64 (.load 4 152 8)) (.lit 1))).eval (c356.envAt k g st.data) = false := by
    refine Eq.trans ?_ (popcnt_pow v.a.N (by have := hT.dim.2; omega))
    show (!CmpOp.apply .eq .W32 (UnOp.apply .popcnt .W64 ((Sym.load 4 152 8).eval (c356.envAt k g st.data))) (BitVec.ofNat 64 1)) = _
    rw [l43]
  have g2 : (Sym.var 2).eval (c356.envAt k g st.data) = BitVec.ofNat 64 v.nq := gv f.g2
  have q2 := nz g2 h0 (by omega)
  have e8 : (Sym.bin .mul .W64 (.var 2) (.lit 8)).eval (c356.envAt k g st.data) = BitVec.ofNat 64 (8 * v.nq) := (nv_mul g2 8).trans (num_eq (Nat.mul_comm _ _))
  refine h.at2.walk hp w356 (by exact ⟨trivial, trivial, rfl, trivial⟩) ⟨fun st1 hl ↦ absurd (q1.symm.trans hl.2.1.1) (by decide), fun st1 hl ↦ absurd (q2.symm.trans hl.2.1.1) (by decide), fun st1 hl ↦ ?_, trivial⟩
  have hrdi : (reg st1.data .rdi).toNat = 8 * v.nq := by
    rw [show reg st1.data .rdi = _ from hl.1.regs .rdi _ r356.2, e8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine (h.malloc hv.ok hl.1 hl.2.2 (Stp := fun _ ↦ False) hmal (by rw [hv.F]; exact hSr) r356.1 hrdi (by omega) rfl (σ := s356) (res := [(.rax, 38)]) (lim := []) (P' := F368 v ob gp gc lp) (hv.F.symm ▸ e356) fun d2 new' hg hp2 hs ↦ ?_).mono
    fun st2 h2 ↦ ⟨_, _, (h2.resolve_right id).choose_spec⟩
  have hF : F368 v ob gp gc lp new' (gC s356 [(.rax, 38)] [] (c356.envAt k g st.data) d2) d2 :=
    { toGh := f.toGh.keep fun j hj ↦ by
        rw [gC_gok s356 [(.rax, 38)] [] _ d2 j (by have : (38 : Nat) ≠ j := by omega
                                                   simp [exOf, this.symm])]
        exact ChunkWalk.gOf_low (N := 30) (by decide) _ hj
      g30 := f.g30, g32 := f.g32, g33 := f.g33, g34 := f.g34, g35 := f.g35, g45 := f.g45, g36 := f.g36, g37 := f.g37, g44 := f.g44, g43 := l43, g50 := e8
      blk := f.blk.keep hs (fun _ ho ↦ mem_blks ho) fun _ _ _ _ ↦ noW, got := hg }
  obtain ⟨r1, r2⟩ := F368.good (k := k) hv _ _ hF hp2
  exact ⟨r1, r2, hF⟩

/-- **The queries are copied**, or `malloc` was refused. -/
theorem t368 (hp : Placed code k) {Sm : Nat} (hcpy : MemcpySpec x.rt Sm) (hS : Sm + 656 ≤ x.S) (h : HAt x k c368 new (F368 v ob gp gc lp new) g st) :
    Ev (fun st' ↦ (∃ qb g', HAt x k c375 (blks (v.cpO qb v.q :: osT v ob gp gc lp)) (F375 v ob gp gc lp qb v.q) g' st') ∨ Runtime.AllocAbort st') st := by
  have f := h.p
  have hnq := hv.sizes
  have h0 := hv.nq0
  have q := ev0 (E := c368.envAt k g st.data) (.var 38)
  refine h.at2.walk hp w368 (by exact ⟨trivial, rfl, trivial⟩) ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  · refine ((h.to hv.ok (F1294.good hv) hv.F hl e368r fun _ _ ↦ f.toGh.keep fun j hj ↦ rfl).at2.walk hp w1294 (by exact ⟨rfl, trivial⟩) ⟨fun st2 hl2 ↦ .done _ (.of_raw hl2.2.2.1 ?_), trivial⟩).mono fun _ h ↦ .inr h
    rw [show reg st2.data .rdi = _ from hl2.1.regs .rdi _ r1294]
    show BitVec.ofNat 64 8 ≠ 0
    decide
  obtain ⟨-, -, rfl, hne⟩ := f.got.resolve_left fun h' ↦ isF q hl.2.1.1 h'.1
  have mb : (g 38, 8 * v.nq) ∈ (g 38, 8 * v.nq) :: blks (osT v ob gp gc lp) := List.mem_cons_self
  have hS' : Sm + x.F ≤ x.S := by rw [hv.F]; exact hS
  obtain ⟨hp1, hs1⟩ := h.leaf hv.ok hl.1 (lim := []) (by rw [hv.F]; decide +kernel) fun _ h ↦ absurd h List.not_mem_nil
  obtain ⟨⟨σr, hh⟩, hdf⟩ := id hp1
  have hr := h.rsp hl.1 r368.1
  obtain ⟨c1, c2⟩ := hv.ok.callee hr hS' hh hdf
  have hbl : Bl ((g 38, 8 * v.nq) :: blks (osT v ob gp gc lp)) (g 38) (8 * v.nq) := ⟨_, mb, Part.whole (by show 0 < 8 * v.nq; omega)⟩
  have hqn : In x.Rd v.a.q (8 * v.nq) := ⟨by have := hv.qw; unfold NoWrap; omega, by omega, fun i hi ↦ q_byte hv (inRange_lt hi)⟩
  have hb1 := hbl.buf hv.ok hr hS' hp1
  have hb2 := hqn.buf hv.ok hr hS' hp1
  have rdi : reg st1.data .rdi = g 38 := hl.1.regs .rdi _ r368.2.1
  have rsi : reg st1.data .rsi = v.a.q := (hl.1.regs .rsi _ r368.2.2.1).trans f.g3
  have rdx : (reg st1.data .rdx).toNat = 8 * v.nq := by rw [show reg st1.data .rdx = _ from hl.1.regs .rdx _ r368.2.2.2, gv (E := c368.envAt k g st.data) f.g50, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have noS : ∀ q, InRange (g 38) (8 * v.nq) q → ¬ scratchRet st1.data Sm q := fun q hq hs ↦ (hv.ok.base_off (hp1.byte mb hq).2).1 (.inl ((hv.ok.low hr hS').2 hs))
  have hpre : MemcpyPre st1.data ∧ StackOk st1.data Sm ∧ DataRule x.rt (CopyMem Sm st1.data) st1.data := by
    refine ⟨?_, c1.1, .of_rt c2 c1 fun q hq ↦ ?_⟩
    · unfold MemcpyPre
      simp only [rdi, rsi, rdx]
      refine ⟨⟨Nat.zero_le _, c1.1.2.1, fun i hi ↦ ?_⟩, hb1.1, hb2.1, hb1.2.1, hb2.2.1, hbl.apartRd hv.ok hp1 hqn, ChunkWalk.apart_of (by omega) (by decide) fun i hi j hj e ↦ noS _ (inRange_lt hi) ?_⟩
      · rw [show rspOf st1.data - BitVec.ofNat 64 0 = rspOf st1.data from BitVec.sub_zero _]
        have := c1.1.2.2 (Sm + i) (by omega)
        rwa [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel] at this
      · rw [e]
        have := inRange_lt (a := rspOf st1.data - BitVec.ofNat 64 Sm) (n := Sm + 8) (i := Sm + j) (by omega)
        rwa [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel] at this
    · rw [rdi, rdx] at hq
      exact (hh.blk mb hq).2
  refine (h.callBlk hv.ok hl.1 hl.2.2 hcpy hpre hS' r368.1 rfl (B := c375) rfl (σ := []) (hv.F.symm ▸ e368) hbl (fun m' hq ↦ ?_) (P' := F375 v ob gp gc lp (g 38) v.q) fun d2 hq hp2 hs2 ↦ ?_).mono fun st2 h2 ↦ .inl ⟨_, _, h2⟩
  · obtain ⟨⟨⟨d, ⟨-, -, ho, hsv⟩, hsd⟩, hk⟩, hdf'⟩ := hq
    rw [rdi, rdx] at ho
    exact ⟨⟨fun q hq ↦ (hsd q fun h ↦ hq (.inr h)).trans (ho q fun h ↦ hq (.inl h)), hsv.1, hk⟩, hdf'⟩
  · obtain ⟨⟨⟨d, ⟨-, hby, -⟩, hsd⟩, -⟩, -⟩ := hq
    rw [rdi, rsi, rdx] at hby
    have hmv : ∀ i < 8 * v.nq, d2.dmem.get? (g 38 + BitVec.ofNat 64 i) = x.m0.dmem.get? (v.a.q + BitVec.ofNat 64 i) := fun i hi ↦
      (hsd _ fun h ↦ noS _ (inRange_lt hi) (LibcWitness.scratch_scratchRet h)).trans ((bytes_moved hby hb2.1 i hi).trans (hp1.read hv.ok (hqn.2.2 i hi)))
    have hF : F375 v ob gp gc lp (g 38) v.q (gC [] [] [] (c368.envAt k g st.data) d2) d2 :=
      { toLo := f.toLo.same fun _ _ ↦ rfl, g38 := rfl
        blk := (f.blk.keep hs2 (fun _ ho ↦ List.mem_cons_of_mem _ (mem_blks ho)) fun o ho q hq hW ↦ h.hp.off (List.mem_cons_of_mem _ (mem_blks ho)) mb (hne _ (mem_blks ho)) hq hW).cons (o := v.cpO (g 38) v.q) hne
          ⟨Nat.le_refl _, fun j hj ↦ (word_moved fun i hi ↦ by rw [shift_add, shift_add]; exact hmv _ (by omega)).trans (hv.qs j hj)⟩ }
    obtain ⟨r1, r2⟩ := F375.good (k := k) hv _ _ hF hp2
    exact ⟨r1, r2, hF⟩

/-- **A word that stays**, as `HAt.again` asks for it. -/
theorem wOk_kept {A B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g' : Nat → BitVec 64} {d' : MachineData} {ex : List Nat} {z : Write} (h : HAt x k A new P g st) (f : Gh v g)
    (hA : ∀ g' d ret, ∀ r < 4, (A.env g' d ret).base r = g' (17 + r)) (hB : ∀ g' d ret, ∀ r < 4, (B.env g' d ret).base r = g' (17 + r)) (hg : ∀ j, j ∉ ex → g' j = g j) (hex : ∀ r < 4, 17 + r ∉ ex) (hz : wOk ex A z = true) :
    z ∈ A.words ∧ (B.envAt k g' d').base z.r = (A.envAt k g st.data).base z.r ∧ z.v.eval (B.envAt k g' d') = z.v.eval (A.envAt k g st.data) ∧
      ∀ i < z.n, x.Fr ((A.envAt k g st.data).base z.r + BitVec.ofNat 64 (z.off + i)) ∨ x.Rd ((A.envAt k g st.data).base z.r + BitVec.ofNat 64 (z.off + i)) := by
  have hF := hv.F
  unfold wOk at hz
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq, beq_iff_eq, Nat.ble_eq] at hz
  obtain ⟨⟨⟨z1, z2⟩, z3⟩, z4⟩ := hz
  have zr : z.r < 4 := by omega
  refine ⟨z1, (hB _ _ _ _ zr).trans ((hg _ (hex _ zr)).trans (hA _ _ _ _ zr).symm), ?_, fun i hi ↦ ?_⟩
  · cases hzv : z.v with
    | var j => rw [hzv] at z4; exact hg j (by simpa using z4)
    | lit n => rfl
    | label l => rfl
    | _ => rw [hzv] at z4; cases z4
  · rw [show (A.envAt k g st.data).base z.r = g (17 + z.r) from hA _ _ _ _ zr]
    rw [z2] at hi
    rcases z3 with ⟨z3, z5⟩ | ⟨z3, z5⟩
    · rw [z3]; exact .inl (hv.ok.frameB h.at2.fixed (by omega)).1
    · rw [z3, Nat.zero_add]
      rcases z5 with (z5 | z5) | z5 <;> rw [z5]
      · exact .inr ((by show In x.Rd (g 18) 8; rw [f.g18]; exact hv.gm : In x.Rd (g 18) 8).2.2 i hi)
      · exact .inr ((by show In x.Rd (g 19) 8; rw [f.g19]; exact hv.gf : In x.Rd (g 19) 8).2.2 i hi)
      · exact .inr ((by show In x.Rd (g 20) 8; rw [f.g20]; exact hv.gc : In x.Rd (g 20) 8).2.2 i hi)

/-- **The sort's code**, from a cut before it to the sorted queries. -/
theorem order_run (hp : Placed code k) {A C : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {PC : Cx → (Nat → BitVec 64) → MachineData → Prop} (h : HAt x k A (blks (v.cpO qb F :: osT v ob gp gc lp)) P g st)
    (f : F375 v ob gp gc lp qb F g st.data) (hR : ∀ p ∈ RQ, A.S.reg p.1 = some p.2) (hw : c1148.words.all (wOk [39] A) = true) (hg0 : ∀ g' d ret, ∀ r < 4, (A.env g' d ret).base r = g' (17 + r)) (hCi : C.i = A.i) (hCv : C.vregs = []) (hCw : C.words = Order.L.words)
    (hCl : C.labels = []) (hCb : ∀ g' d ret, (C.env g' d ret).base 1 = g' 3)
    (hCr : ∀ q ∈ C.regs, q ∈ Order.R ∨ q = (.rsi, .var 2) ∧ reg st.data .rsi = BitVec.ofNat 64 v.nq) (hG : ∀ (y : Fx) (u : Cx), Order.Here y u → Good y k C u.new (PC u))
    (hPC : ∀ (u : Cx) (g' : Nat → BitVec 64), u.T = v.q → u.n = v.nq → u.p = qb → ProverX64V3Clmul.Whir.Open.Groups.Base u g' → PC u g' st.data)
    (hrun : ∀ (y : Fx) (u : Cx) (g' : Nat → BitVec 64), Order.Here y u → u.n < 2 ^ 60 → HAt y k C u.new (PC u) g' st → Ev (Order.Sorted y k u) st) :
    Ev (fun st' ↦ ∃ g', HAt x k c1148 (blks (v.onceO qb :: osT v ob gp gc lp)) (F385 v ob gp gc lp qb) g' st') st := by
  have hx := hv.ok
  have hF := hv.F
  have hnq := hv.sizes
  have h0 := hv.nq0
  have hfx := h.at2.fixed
  have hbs := hx.fb hfx
  have hrs := hx.rsp
  have rg : ∀ {r s}, (r, s) ∈ RQ → st.data.regs.get64 r = s.eval (A.envAt k g st.data) := fun {r s} hm ↦ h.at2.m.regs r s (hR _ hm)
  have rsp : rspOf st.data = g 17 + BitVec.ofNat 64 8 := by
    have := rg (r := .rsp) (s := .ptr 0 8) (by simp [RQ])
    rw [show rspOf st.data = st.data.regs.get64 .rsp from rfl, this]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
    rw [show (A.envAt k g st.data).base 0 = g 17 from hg0 _ _ _ 0 (by decide)]
    rfl
  obtain ⟨⟨σ, hh⟩, hdf⟩ := id h.hp
  have mb : (qb, 8 * v.nq) ∈ blks (v.cpO qb F :: osT v ob gp gc lp) := List.mem_cons_self
  obtain ⟨w, hwd⟩ : ∃ w, w = g 17 + BitVec.ofNat 64 40 := ⟨_, rfl⟩
  have hr : rspOf st.data - 8#64 = rspOf x.m0 - BitVec.ofNat 64 x.F := by rw [rsp, base_eq hfx]; bv_omega
  have hwn : w.toNat = (g 17).toNat + 40 := by rw [hwd, toNat_add_ofNat _ _ (by omega)]
  have inw : ∀ q, InRange w 8 q ↔ (g 17).toNat + 40 ≤ q.toNat ∧ q.toNat < (g 17).toNat + 48 := fun q ↦ by rw [inRange_iff (by omega), hwn]
  have hi1 : ∀ q, InRange w 8 q → x.Fr q := fun q hq ↦ by
    have := (inw q).mp hq
    unfold Fx.Fr
    omega
  have hi2 : ∀ q, InRange w 8 q → ¬ scratchRet (innerM st.data w (BitVec.ofNat 64 v.nq)) 0 q := fun q hq hs ↦ by
    have h1 := (inw q).mp hq
    have e : rspOf (innerM st.data w (BitVec.ofNat 64 v.nq)) - BitVec.ofNat 64 0 = g 17 := by
      show rspOf st.data - 8#64 - 0#64 = _
      rw [rsp]; bv_omega
    unfold scratchRet at hs
    rw [e, inRange_iff (by omega)] at hs
    omega
  obtain ⟨hy, hp0⟩ := inner_ok hx hh hdf hr mb hi1 hi2
  obtain ⟨y, hyd⟩ : ∃ y, y = x.inner σ st.data w (BitVec.ofNat 64 v.nq) (qb, 8 * v.nq) := ⟨_, rfl⟩
  obtain ⟨u, hud⟩ : ∃ u : Cx, u = ⟨v.nq, 0, v.q, w, reg st.data .rdi, qb⟩ := ⟨_, rfl⟩
  have un : u.n = v.nq := by rw [hud]
  have up : u.p = qb := by rw [hud]
  have unew : u.new = [(qb, 8 * v.nq)] := by rw [hud]; rfl
  have hw8 : In y.Rd w 8 := by rw [hyd]; exact ⟨by unfold NoWrap; omega, by decide, fun i hi ↦ inRange_lt hi⟩
  have hH : Order.Here y u := ⟨hyd ▸ hy, by rw [hyd]; rfl, by rw [un]; exact h0, by rw [hud]; exact hw8⟩
  obtain ⟨g1, hg1⟩ : ∃ g1, g1 = g0 y (fun j ↦ if j = 18 then gotAddr "malloc" else qb) := ⟨_, rfl⟩
  have g12 : g1 2 = BitVec.ofNat 64 v.nq := by rw [hg1, hyd]; rfl
  have g13 : g1 3 = w := by rw [hg1, hyd]; rfl
  have g119 : g1 19 = qb := by rw [hg1]; rfl
  have hB : ProverX64V3Clmul.Whir.Open.Groups.Base u g1 := ⟨by rw [g12, un], by rw [g13, hud], by rw [hg1, hyd, hud]; rfl, by rw [hg1]; rfl, by rw [g119, up]⟩
  have hPC1 := hPC u g1 (by rw [hud]; rfl) un up hB
  have hp0' : Hp y u.new st.data := by rw [hyd, unew]; exact hp0
  obtain ⟨hRg, hal⟩ := hG y u hH g1 st.data hPC1 hp0'
  have hst : HAt y k C u.new (PC u) g1 st := by
    refine .start hH.ok (hg1 ▸ g0_fixed y _) hp0' hRg (by rw [hCi]; exact h.at2.pc) hCv (fun q hq ↦ ?_) (fun z hz i hi ↦ ?_) (fun q hq ↦ by rw [hCl] at hq; cases hq) hal (fun _ _ ↦ by rw [hyd]; rfl) hPC1
    · rcases hCr q hq with hq | ⟨rfl, hsi⟩
      · simp only [Order.R, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · show rspOf st.data = BinOp.apply .add .W64 (g1 3) (BitVec.ofNat 64 18446744073709551584)
          rw [ChunkWalk.add64, g13, rsp, hwd]; bv_omega
        · exact (rg (r := .r14) (s := .var 38) (by simp [RQ])).trans (f.g38.trans g119.symm)
        all_goals rw [hg1, hyd]; rfl
      · exact hsi.trans g12.symm
    · rw [hCw] at hz
      obtain rfl := List.mem_singleton.mp hz
      have hm : fw 32 (.var 2) ∈ A.words := by
        have := List.all_eq_true.mp hw (fw 32 (.var 2)) (by decide +kernel)
        unfold wOk at this
        simp only [Bool.and_eq_true] at this
        simpa using this.1.1.1
      have hk := h.at2.m.known _ hm i hi
      show st.data.dmem.get? ((C.env g1 st.data _).base 1 + BitVec.ofNat 64 (0 + i)) = some (NativeRustcX64.Sym.byteOf (g1 2) i)
      rw [hCb, g13, hwd, shift_add, g12, ← f.g2]
      have hk : st.data.dmem.get? ((A.env g st.data _).base 0 + BitVec.ofNat 64 (40 + i)) = some (NativeRustcX64.Sym.byteOf (g 2) i) := hk
      rw [hg0 _ _ _ 0 (by decide)] at hk
      rw [Nat.zero_add]
      exact hk
  have hn60 : u.n < 2 ^ 60 := by rw [un]; omega
  refine ((hrun y u g1 hH hn60 hst).bind fun st1 ⟨G, h1⟩ ↦ Order.r1114 hp hH hn60 _ 1 G st1 (Nat.le_refl _) h1).mono fun st2 ⟨m, G, G', g2, h2⟩ ↦ ?_
  have f2 := h2.p
  have gfix : ∀ r : Reg64, g2 r.idx = y.m0.regs.get64 r := h2.at2.fixed.regs
  have rg2 : ∀ {r s}, Order.c1148.S.reg r = some s → st2.data.regs.get64 r = s.eval (Order.c1148.envAt k g2 st2.data) := fun {r s} hm ↦ h2.at2.m.regs r s hm
  have hsv : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st.data.regs.get64 r := fun r hr' ↦ by
    have e14 : st.data.regs.get64 .r14 = qb := (rg (r := .r14) (s := .var 38) (by simp [RQ])).trans f.g38
    cases r
    all_goals try exact absurd hr' (by decide)
    · exact (rg2 (r := .rbx) (s := .var 1) (by decide +kernel)).trans ((gfix .rbx).trans (by rw [hyd]; rfl))
    · exact (rg2 (r := .rbp) (s := .var 7) (by decide +kernel)).trans ((gfix .rbp).trans (by rw [hyd]; rfl))
    · exact (rg2 (r := .r12) (s := .var 12) (by decide +kernel)).trans ((gfix .r12).trans (by rw [hyd]; rfl))
    · exact (rg2 (r := .r13) (s := .var 13) (by decide +kernel)).trans ((gfix .r13).trans (by rw [hyd]; rfl))
    · exact (rg2 (r := .r14) (s := .var 19) (by decide +kernel)).trans (f2.g19.trans (up.trans e14.symm))
    · exact (rg2 (r := .r15) (s := .var 15) (by decide +kernel)).trans ((gfix .r15).trans (by rw [hyd]; rfl))
  have h2' : HAt (x.inner σ st.data w (BitVec.ofNat 64 v.nq) (qb, 8 * v.nq)) k Order.c1148 [(qb, 8 * v.nq)] (F110 u m G G') g2 st2 := by rw [← unew, ← hyd]; exact h2
  have hnd := List.nodup_cons.mp f.blk.nd
  obtain ⟨hp2, hs2⟩ := inner_done hx hh hdf hr mb (kp := blks (osT v ob gp gc lp)) hy h2' hsv fun z ↦ ⟨fun hz ↦ ⟨List.mem_cons_of_mem _ hz, fun e ↦ by subst e; exact hnd.1 hz⟩, fun hz ↦ (List.mem_cons.mp hz.1).resolve_left hz.2⟩
  have hsF : ∀ q, x.Fr q ∨ x.Rd q → st2.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ hs2 q (hq.imp_right .inl) fun hc ↦ by
    have := hx.base_off (h.hp.byte mb hc).2
    exact hq.elim (fun h ↦ this.1 (.inl (hx.fr h))) this.2
  have hgr := (ProverX64V3Clmul.Whir.Open.Kept.groups ⟨0, 0, fun _ _ ↦ default⟩ f2.srt f2.kept (qs := v.a.qs) un fun i hi ↦ by rw [hud]; show v.q i >>> 0 = v.a.qs[i] >>> 0; rw [show v.q i = v.a.qs[i] from List.getD_eq_getElem _ _ hi]).trans (once_groups v)
  have hml : v.once.length = m := by rw [← hgr]; simp
  have hmn : m ≤ v.nq := un ▸ f2.kept.le
  obtain ⟨g3, hg3⟩ : ∃ g3, g3 = fun j ↦ if j = 39 then BitVec.ofNat 64 m else g j := ⟨_, rfl⟩
  have g3l : ∀ j, j ≠ 39 → g3 j = g j := fun j hj ↦ by rw [hg3]; exact ite_eq_right hj
  have hF3 : F385 v ob gp gc lp qb g3 st2.data :=
    { toLo := f.toLo.same fun j hj ↦ g3l j (by omega)
      g38 := (g3l _ (by decide)).trans f.g38, g39 := by rw [hg3, hml]; rfl
      blk := by
        refine Blk.cons ⟨hnd.2, fun o ho ↦ o.stay _ _ (fun q hq ↦ hs2 q (.inr (.inr (.inr ⟨_, mem_blks ho, hq⟩))) fun hc ↦ h.hp.off (List.mem_cons_of_mem _ (mem_blks ho)) mb (f.blk.ne ho) hq hc) (f.blk.all o (List.mem_cons_of_mem _ ho))⟩
          (fun z hz e ↦ hnd.1 (show (qb, 8 * v.nq) ∈ _ from (show z = (qb, 8 * v.nq) from e) ▸ hz)) ⟨by rw [hml]; omega, fun j hj ↦ ?_⟩
        rw [hml] at hj
        have hb := f2.has j (by rw [un]; omega)
        rw [up] at hb
        rw [show wordOf st2.data.dmem (at8 qb j) 8 = G' j from hb, ← hgr]
        show G' j = ((List.range m).map G').getD j 0
        rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range] }
  obtain ⟨hR3, hal3⟩ := F1148.good (k := k) hv _ _ hF3 hp2
  refine ⟨g3, h.again hx hp2 hsF (fun j hj ↦ g3l j (by omega)) hR3 h2.at2.pc rfl (fun q hq ↦ ?_) (fun z hz ↦ ?_) (fun q hq ↦ ?_) hal3 hF3⟩
  · have hq : q ∈ RQ ++ [(Reg64.r8, Sym.var 39)] := hq
    simp only [RQ, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · show st2.data.regs.get64 .rsp = g3 17 + BitVec.ofInt 64 8
      rw [rg2 (r := .rsp) (s := .bin .add .W64 (.var 3) (.lit 18446744073709551584)) (by decide +kernel), g3l _ (by decide)]
      show BinOp.apply .add .W64 (g2 3) (BitVec.ofNat 64 18446744073709551584) = _
      rw [ChunkWalk.add64, f2.g3, show u.q = w by rw [hud], hwd]
      bv_omega
    · exact (hsv .rbp rfl).trans ((rg (r := .rbp) (s := .var 22) (by simp [RQ])).trans (g3l 22 (by decide)).symm)
    · exact (hsv .r14 rfl).trans ((rg (r := .r14) (s := .var 38) (by simp [RQ])).trans (g3l 38 (by decide)).symm)
    · exact (hsv .r15 rfl).trans ((rg (r := .r15) (s := .var 37) (by simp [RQ])).trans (g3l 37 (by decide)).symm)
    · refine (rg2 (r := .r8) (s := .var 21) (by decide +kernel)).trans (f2.g21.trans ?_)
      rw [hg3]; rfl
  · exact .inl (wOk_kept hv h f.toGh hg0 (fun g' d ret r hr ↦ by rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl <;> rfl) (fun j hj ↦ g3l j (by simpa using hj)) (by decide) (List.all_eq_true.mp hw z hz))
  · have hq : q ∈ L.labs := hq
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact (g3l 18 (by decide)).trans f.g18
    · exact (g3l 19 (by decide)).trans f.g19
    · exact (g3l 20 (by decide)).trans f.g20

omit hv [Host] in
/-- One query is sorted. -/
theorem Blk.one {os : List Obj} {d : DataMem} {a : Nat} (h : Blk (v.cpO qb v.q :: os) d) (ho : v.once = [a]) (hq : v.q 0 = a) (h0 : 0 < v.nq) : Blk (v.onceO qb :: os) d := by
  refine ⟨h.nd, fun o ho' ↦ (List.mem_cons.mp ho').elim (fun e ↦ ?_) fun h' ↦ h.all o (List.mem_cons_of_mem _ h')⟩
  subst e
  refine ⟨by rw [ho]; show 8 * 1 ≤ 8 * v.nq; omega, fun j hj ↦ ?_⟩
  rw [ho] at hj
  obtain rfl : j = 0 := by simpa using hj
  show _ = v.once.getD 0 0
  rw [ho]
  exact ((h.all _ List.mem_cons_self).2 0 h0).trans hq

/-- **The sort is chosen**: the library's, the inlined one, or none for one query. -/
theorem t375 (hp : Placed code k) {Ss : Nat} (hsort : ProverX64V3Clmul.Whir.Sorts.UsizeSpec x.rt Ss) (hS : Ss + 656 ≤ x.S) (h : HAt x k c375 (blks (v.cpO qb v.q :: osT v ob gp gc lp)) (F375 v ob gp gc lp qb v.q) g st) :
    Ev (fun st' ↦ (∃ F g', HAt x k c1310 (blks (v.cpO qb F :: osT v ob gp gc lp)) (F1112 v ob gp gc lp qb F) g' st') ∨
      (2 ≤ v.nq ∧ ∃ g', HAt x k c1077 (blks (v.cpO qb v.q :: osT v ob gp gc lp)) (F375 v ob gp gc lp qb v.q) g' st') ∨ ∃ g', HAt x k c385 (blks (v.onceO qb :: osT v ob gp gc lp)) (F385 v ob gp gc lp qb) g' st') st := by
  have f := h.p
  have hx := hv.ok
  have hnq := hv.sizes
  have h0 := hv.nq0
  have g2 : (Sym.var 2).eval (c375.envAt k g st.data) = BitVec.ofNat 64 v.nq := gv f.g2
  have q21 := nv_not (nv_lt g2 (nv_lit 21) (by omega) (by decide))
  have q1 := nv_not (nv_eq g2 (nv_lit 1) (by omega) (by decide))
  refine h.at2.walk hp w375 (by exact ⟨rfl, trivial, trivial, trivial⟩) ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ .done _ (.inr (.inl ⟨by have := isT q1 hl.2.1.2.1; omega, _, h.to hx (F1077.good hv) hv.F hl e375s fun _ hs ↦ ?_⟩)),
    fun st1 hl ↦ .done _ (.inr (.inr ⟨_, h.to hx (F385.good hv) hv.F hl e375o fun _ hs ↦ ?_⟩)), trivial⟩
  · have e21 := isT q21 hl.2.1.1
    obtain ⟨hp1, hs1⟩ := h.leaf hx hl.1 (lim := []) (by rw [hv.F]; decide +kernel) fun _ h ↦ absurd h List.not_mem_nil
    obtain ⟨⟨σr, hh⟩, hdf⟩ := id hp1
    have hr := h.rsp hl.1 r375.1
    have hS' : Ss + x.F ≤ x.S := by rw [hv.F]; exact hS
    obtain ⟨c1, c2⟩ := hx.callee hr hS' hh hdf
    have hrdi : reg st1.data .rdi = qb := (hl.1.regs .rdi _ r375.2.1).trans f.g38
    have hrsi : (reg st1.data .rsi).toNat = v.nq := by rw [show reg st1.data .rsi = _ from hl.1.regs .rsi _ r375.2.2, g2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hmem : (qb, 8 * v.nq) ∈ blks (v.cpO qb v.q :: osT v ob gp gc lp) := List.mem_cons_self
    have hsz := hp1.size hmem
    have hsz : 0 < 8 * v.nq ∧ 8 * v.nq < 2 ^ 63 ∧ qb ≠ 0 ∧ qb.toNat + 8 * v.nq < 2 ^ 64 := hsz
    have hnw : NoWrap qb (8 * v.nq) := hp1.noWrap hmem
    have hb1 := f.blk.keep hs1 (fun _ ho ↦ mem_blks ho) fun _ _ _ _ ↦ noW
    have hH1 : Has v.nq v.q qb st1.data := (hb1.all _ List.mem_cons_self).2
    have hus := hH1.usizes (fun i hi ↦ (hp1.byte hmem (inRange_lt hi)).1) hnw
    have hlen : ((List.range v.nq).map v.q).length = v.nq := by simp
    have hbf := Bl.buf hx hr hS' hp1 (b := qb) (n := 8 * v.nq) ⟨_, hmem, Part.whole hsz.1⟩
    have hRg : ProverAsm.Statement.Commit.X64.Regions σr st1.data Ss [(qb, 8 * v.nq)] := by
      refine ⟨fun r hr' ↦ ?_, List.pairwise_singleton _ _⟩
      obtain rfl := List.mem_singleton.mp hr'
      exact ⟨⟨hnw, hbf.2.2⟩, fun i hi ↦ (hh.blk hmem (inRange_lt hi)).2, hh.rtAt.2.2.2.1 _ (hh.mem_live hmem)⟩
    refine (h.call hx hl.1 hl.2.2 (Stp := fun _ ↦ False) (fun m hm ↦ (hsort σr ((List.range v.nq).map v.q) m hm).mono fun _ h ↦ .inl h) ?_ rfl (B := c1310) (σ := []) (res := []) (lim := [])
      (clim := []) (hv.F.symm ▸ e375) (fun _ h ↦ h) h.regs (W := InRange qb (8 * v.nq)) (fun q hq ↦ .inr ?_) (P' := fun new' g d ↦ ∃ F, new' = blks (v.cpO qb F :: osT v ob gp gc lp) ∧ F1112 v ob gp gc lp qb F g d) fun d2 hq ↦ ?_).mono
      fun st2 h2 ↦ ?_
    · rw [ProverAsm.Contract.Sort.SortPre, hrdi, hlen]
      exact ⟨c1, hus.2, hrsi, e21 |> Nat.le_of_not_lt, hsz.2.2.2, hsz.2.1, hRg, hdf, c2.1⟩
    · obtain ⟨e1, e2⟩ := hx.base_off (hp1.byte hmem hq).2
      refine ⟨fun hf ↦ e1 (.inl (hx.fr hf)), e2, fun r b' n' hr0 hb' hin ↦ ?_⟩
      rcases h.regs.get r b' n' hr0 hb' with h1 | h1
      · obtain ⟨j, hj, rfl⟩ := exists_off (b := (b', n')) hin
        exact e2 (h1.2.2.2.2 j hj)
      · exact absurd h1.1 (by rw [show c375.born = [] from rfl]; exact List.not_mem_nil)
    · obtain ⟨σ', ys, hpost, hlv, hno, hys, hperm, hsrt, hdf'⟩ := hq
      rw [hrdi, hlen] at hpost hno
      rw [hrdi] at hys
      have hE := Eff.inplace hx hr hS' hh hdf hpost hlv hno (fun q hq ↦ .inr ⟨_, hmem, hq⟩) hdf'
      have hl' : ys.length = v.nq := by rw [hperm.length_eq, hlen]
      have hF : F1112 v ob gp gc lp qb (fun i ↦ if i < v.nq then ys.getD i 0 else v.q i) (gC [] [] [] (c375.envAt k g st.data) d2) d2 :=
        { toLo := f.toLo.same fun _ _ ↦ rfl, g38 := f.g38, srt := srt_of hperm hsrt, n2 := by omega
          blk := hb1.head (o' := v.cpO qb _) (fun q hq hn ↦ hE.same q (.inr hq) hn) rfl (fun y hy q hq hW ↦ hp1.off (mem_blks (List.mem_cons_of_mem _ hy)) hmem (hb1.ne hy) hq hW) ⟨Nat.le_refl _, fun j hj ↦ by
            simp only [ite_eq_left hj]
            rw [List.getD_eq_getElem _ _ (by omega)]
            exact (ProverAsm.Bus.X64.wordAt_of_usizeAt (hys j (by omega))).2⟩ }
      exact ⟨_, hE, (F1310.good (k := k) hv _ _ hF hE.hp).1, fun _ h ↦ absurd h List.not_mem_nil, fun _ ↦ ⟨fun i ↦ if i < v.nq then ys.getD i 0 else v.q i, rfl, hF⟩⟩
    · obtain ⟨new', h2⟩ := h2.resolve_right id
      obtain ⟨F, rfl, h3⟩ := h2.p
      exact .inl ⟨F, _, { h2 with p := h3 }⟩
  · exact { toLo := f.toLo.same fun _ _ ↦ rfl, g38 := f.g38, blk := f.blk.keep hs (fun _ ho ↦ mem_blks ho) fun _ _ _ _ ↦ noW }
  · have e1 : v.a.qs.length = 1 := not_not.mp (isF q1 hl.2.1.1)
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp e1
    have ho : v.once = [a] := by unfold Vw.once; rw [ha]; simp [dedupAdjacent]
    have hq0 : v.q 0 = a := by unfold Vw.q; rw [ha]; rfl
    exact { toLo := f.toLo.same fun j hj ↦ ChunkWalk.gOf_none (by have h9 : (j == 39) = false := (by rw [beq_eq_false_iff_ne]; omega); simp [List.lookup, h9])
            g38 := f.g38, g39 := by rw [ho]; rfl
            blk := (f.blk.keep hs (fun _ ho ↦ mem_blks ho) fun _ _ _ _ ↦ noW).one ho hq0 h0 }

/-- **The sorted queries, after the library's sort.** -/
theorem t1112 (hp : Placed code k) (h : HAt x k c1310 (blks (v.cpO qb F :: osT v ob gp gc lp)) (F1112 v ob gp gc lp qb F) g st) :
    Ev (fun st' ↦ ∃ g', HAt x k c1148 (blks (v.onceO qb :: osT v ob gp gc lp)) (F385 v ob gp gc lp qb) g' st') st := by
  have f := h.p
  refine h.at2.walk hp w1310 (by exact ⟨trivial, trivial⟩) ⟨fun st1 hl ↦ ?_, trivial⟩
  have h1 := h.to hv.ok (F1112.good (F := F) (ob := ob) (gp := gp) (gc := gc) (lp := lp) (qb := qb) hv) hv.F hl e1310 fun _ hs ↦
    { toLo := f.toLo.same fun _ _ ↦ rfl, g38 := f.g38, srt := f.srt, n2 := f.n2, blk := f.blk.keep hs (fun _ ho ↦ mem_blks ho) fun _ _ _ _ ↦ noW }
  exact order_run hv hp (C := Order.c1112) (PC := fun u ↦ F261 u F) h1 h1.p.toF375 (by decide +kernel) w1148b (fun g' d ret r hr ↦ by rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl <;> rfl) rfl rfl rfl rfl
    (fun _ _ _ ↦ rfl) (fun _ hq ↦ .inl hq) (fun _ _ hy ↦ Order.F261.good hy F)
    (fun u g' e1 e2 e3 hB ↦ { toBase := hB, n2 := by rw [e2]; exact f.n2, srt := by rw [e1, e2]; exact f.srt, has := by rw [e2, e3]; exact (h1.p.blk.all _ List.mem_cons_self).2 })
    fun y u g' hy _ h' ↦ (Order.s1112 hp hy h').mono fun _ h ↦ ⟨F, h⟩

/-- **The sorted queries, by the inlined sort.** -/
theorem t1077 (hp : Placed code k) (hn2 : 2 ≤ v.nq) (h : HAt x k c1077 (blks (v.cpO qb v.q :: osT v ob gp gc lp)) (F375 v ob gp gc lp qb v.q) g st) :
    Ev (fun st' ↦ ∃ g', HAt x k c1148 (blks (v.onceO qb :: osT v ob gp gc lp)) (F385 v ob gp gc lp qb) g' st') st := by
  have f := h.p
  exact order_run hv hp (C := Order.c1077) (PC := F79) h f (by decide +kernel) w1148a (fun g' d ret r hr ↦ by rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl <;> rfl) rfl rfl rfl rfl
    (fun _ _ _ ↦ rfl) (fun q hq ↦ (List.mem_append.mp (show q ∈ Order.R ++ [(.rsi, .var 2)] from hq)).imp id fun h' ↦ ⟨List.mem_singleton.mp h', (h.at2.m.regs .rsi (.var 2) (by decide +kernel)).trans f.g2⟩) (fun _ _ hy ↦ Order.F79.good hy)
    (fun u g' e1 e2 e3 hB ↦ { toBase := hB, n2 := by rw [e2]; exact hn2, has := by rw [e1, e2, e3]; exact (f.blk.all _ List.mem_cons_self).2 })
    fun y u g' hy hn h' ↦ Order.s1077 hp hy hn h'

theorem t1148 (hp : Placed code k) (h : HAt x k c1148 (blks (v.onceO qb :: osT v ob gp gc lp)) (F385 v ob gp gc lp qb) g st) :
    Ev (fun st' ↦ ∃ g', HAt x k c385 (blks (v.onceO qb :: osT v ob gp gc lp)) (F385 v ob gp gc lp qb) g' st') st := by
  have f := h.p
  exact h.at2.walk hp w1148 (by exact ⟨trivial, trivial⟩) ⟨fun st1 hl ↦ .done _ ⟨_, h.to hv.ok (F385.good hv) hv.F hl e1148 fun _ hs ↦
    { toLo := f.toLo.same fun _ _ ↦ rfl, g38 := f.g38, g39 := f.g39, blk := f.blk.keep hs (fun _ ho ↦ mem_blks ho) fun _ _ _ _ ↦ noW }⟩, trivial⟩

/-- **The queries sorted, each once**, from the local tree on, or a refused allocation. -/
theorem once_done (hp : Placed code k) (hT : Tr x v) {Sm Sc Ss : Nat} (hmal : MallocSpec x.rt Sm) (hcpy : MemcpySpec x.rt Sc) (hsort : ProverX64V3Clmul.Whir.Sorts.UsizeSpec x.rt Ss) (hSm : Sm + 656 ≤ x.S) (hSc : Sc + 656 ≤ x.S)
    (hSs : Ss + 656 ≤ x.S) (h : HAt x k c356 (blks (v.locs lp ++ osG v ob gp gc)) (F356 v ob gp gc lp) g st) :
    Ev (fun st' ↦ (∃ qb g', HAt x k c385 (blks (v.onceO qb :: (v.locs lp ++ osG v ob gp gc))) (F385 v ob gp gc lp qb) g' st') ∨ Runtime.AllocAbort st') st :=
  (t356 hv hp hT hmal hSm h).bind fun st1 ⟨new, g1, h1⟩ ↦ (t368 hv hp hcpy hSc h1).bind fun st2 h2 ↦ by
    rcases h2 with ⟨qb, g2, h2⟩ | h2
    · refine (t375 hv hp hsort hSs h2).bind fun st3 h3 ↦ ?_
      rcases h3 with ⟨F, g3, h3⟩ | ⟨hn2, g3, h3⟩ | h3
      · exact (t1112 hv hp h3).bind fun st4 ⟨g4, h4⟩ ↦ (t1148 hv hp h4).mono fun _ h ↦ .inl ⟨qb, h⟩
      · exact (t1077 hv hp hn2 h3).bind fun st4 ⟨g4, h4⟩ ↦ (t1148 hv hp h4).mono fun _ h ↦ .inl ⟨qb, h⟩
      · exact .done _ (.inl ⟨qb, h3⟩)
    · exact .done _ (.inr h2)

end

end

#guard_axioms once_done

end ProverX64V3Clmul.Whir.LigeroOpen
