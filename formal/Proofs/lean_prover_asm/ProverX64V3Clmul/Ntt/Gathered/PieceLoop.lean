module

public import ProverX64V3Clmul.Ntt.Gathered.GatherSite
public import ProverX64V3Clmul.Ntt.Gathered.PieceCall
public import ProverX64V3Clmul.Ntt.Gathered.StreamSite
public import ProverX64V3Clmul.Ntt.Gathered.Word

/-!
# `GatheredPass::run`'s closure: a plain drain copies the group

For any copy of the loops (`PieceSite`) and any `R` rows of `K` pieces apart (`POk`): from the first row's head
(`PRow` at `0`) the machine reaches the exit with every piece at its place in the window (`PFin`), no other byte
changed but the calls' stack and the three spill slots (`Stk`), RSP and the registers `keep` kept, those the row's end
reloads with their words (`piece_loop`). Between the calls the machine is at `PRet`: a piece just copied.
-/

namespace ProverX64V3Clmul.Ntt.Gathered

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Witness.X64.Tramp.Run (apart_of_ne)
open ProverX64V3Clmul.Ntt.HandOver (inRange_base inRange_add')

@[expose] public section

/-- **A piece loop's data**: RSP `F`, the callee's stack bytes `Sc`, the group's first word `D0` in the window and `B0`
in the buffer, the rows' stride `RS` and the pieces' `ps` in words, `R` rows of `K` pieces of `pc` words, the memory
`d0` at the loops' start, piece `q` from `src q` to `dst q`, the kept registers' values, the frame's words `rw`. -/
structure PArgs where
  F : BitVec 64
  Sc : Nat
  D0 : BitVec 64
  B0 : BitVec 64
  RS : Nat
  ps : Nat
  pc : Nat
  K : Nat
  R : Nat
  d0 : DataMem
  dst : Nat → BitVec 64
  src : Nat → BitVec 64
  r0 : Reg64 → BitVec 64
  rw : Nat → BitVec 64

/-- The bytes a loop's calls and spills (at the offsets `sl`) use. -/
abbrev PArgs.Stk (x : PArgs) (sl : List Nat) : BitVec 64 → Prop := StkB x.F x.Sc sl

/-- **The hypotheses a loop of calls needs of memory**, with the spills `sl` and the words `rd` it reads: the pieces
apart, the frame and `memcpy`'s slot. -/
structure FOk [Kraken.Labels] (x : PArgs) (sl rd : List Nat) : Prop where
  pieces : Pieces x.dst x.src (8 * x.pc) (x.R * x.K) (x.Stk sl)
  geo : CallGeo x.F x.Sc x.d0 x.dst x.src (8 * x.pc) (x.R * x.K) (x.Stk sl)
  lt : 8 * (x.R * x.K * x.pc) < 2 ^ 64
  fmap : Mapped x.d0 (x.F - 8#64) frN
  fnw : x.F.toNat + frN ≤ 2 ^ 64
  got : Wd x.d0 (gotAddr "memcpy") (Kraken.Labels.label! "memcpy").toBitVec
  gnw : NoWrap (gotAddr "memcpy") 8
  gfr : Apart (x.F - 8#64) frN (gotAddr "memcpy") 8
  goff : ∀ i < 8, ¬ x.Stk sl (gotAddr "memcpy" + BitVec.ofNat 64 i) ∧
    ∀ q < x.R * x.K, ¬ InRange (x.dst q) (8 * x.pc) (gotAddr "memcpy" + BitVec.ofNat 64 i)
  rd : ∀ o ∈ rd, Wd x.d0 (x.F + BitVec.ofNat 64 o) (x.rw o)
  foff : ∀ i < 168, ∀ q < x.R * x.K, ¬ InRange (x.dst q) (8 * x.pc) (x.F + BitVec.ofNat 64 i)

/-- **A plain drain's hypotheses.** -/
structure POk [Kraken.Labels] (L : PieceSite) (x : PArgs) : Prop extends FOk x L.slots L.reads where
  kPos : 0 < x.K
  dstE : ∀ i < x.R, ∀ j < x.K, x.dst (i * x.K + j) = x.D0 + BitVec.ofNat 64 (8 * (i * x.RS + j * x.ps))
  srcE : ∀ q < x.R * x.K, x.src q = x.B0 + BitVec.ofNat 64 (8 * (q * x.pc))
  eW : x.rw L.oW = BitVec.ofNat 64 (x.K * x.pc)
  eRW : x.rw L.oRW = BitVec.ofNat 64 (x.K * x.pc)
  eRB : x.rw L.oRB = BitVec.ofNat 64 (8 * (x.K * x.pc))
  eST : x.rw L.oST = BitVec.ofNat 64 (8 * x.RS)

/-- The registers over all rows. -/
structure PReg (L : PieceSite) (x : PArgs) (d : MachineData) : Prop where
  pc : reg d L.pc = BitVec.ofNat 64 x.pc
  by_ : reg d L.by_ = BitVec.ofNat 64 (8 * x.pc)
  st : reg d L.st = BitVec.ofNat 64 (8 * x.ps)
  keep : ∀ r ∈ L.keep, reg d r = x.r0 r

/-- The words left at row `i`, its place, its words in the buffer. -/
def PArgs.vRem (x : PArgs) (i : Nat) : BitVec 64 := BitVec.ofNat 64 ((x.R - i) * (x.K * x.pc))
/-- Row `i`'s place. -/
def PArgs.vDst (x : PArgs) (i : Nat) : BitVec 64 := x.D0 + BitVec.ofNat 64 (8 * (i * x.RS))
/-- Row `i`'s words in the buffer. -/
def PArgs.vSrc (x : PArgs) (i : Nat) : BitVec 64 := x.B0 + BitVec.ofNat 64 (8 * (i * (x.K * x.pc)))

/-- **At row `i`'s head.** -/
structure PRow (L : PieceSite) (x : PArgs) (i : Nat) (d : MachineData) : Prop where
  lt : i < x.R
  rsp : reg d .rsp = x.F
  regs : PReg L x d
  rem : reg d L.rem = x.vRem i
  dstH : reg d L.dstH = x.vDst i
  srcH : reg d L.srcH = x.vSrc i
  df : d.df = false
  mem : Copied x.d0 x.dst x.src (8 * x.pc) (x.Stk L.slots) (i * x.K) d.dmem

/-- **Row `i`'s cursors in the spill slots.** -/
structure Spill (L : PieceSite) (x : PArgs) (i : Nat) (d : DataMem) : Prop where
  rem : Wd d (x.F + BitVec.ofNat 64 L.sRem) (x.vRem i)
  dst : Wd d (x.F + BitVec.ofNat 64 L.sDst) (x.vDst i)
  src : Wd d (x.F + BitVec.ofNat 64 L.sSrc) (x.vSrc i)

/-- **Around the call on piece `j` of row `i`**, RSP and the `n` pieces copied apart: the cursors at the piece, the
words left after it. -/
structure PIn (L : PieceSite) (x : PArgs) (i j n : Nat) (d : MachineData) : Prop where
  lt : i < x.R
  jlt : j < x.K
  regs : PReg L x d
  iRem : reg d L.iRem = BitVec.ofNat 64 ((x.K - (j + 1)) * x.pc)
  dst : reg d L.dst = x.dst (i * x.K + j)
  src : reg d L.src = x.src (i * x.K + j)
  df : d.df = false
  spill : Spill L x i d.dmem
  mem : Copied x.d0 x.dst x.src (8 * x.pc) (x.Stk L.slots) n d.dmem

/-- **At the call on piece `j` of row `i`.** -/
structure PCall [Host] (L : PieceSite) (x : PArgs) (k i j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Kraken.Labels.label! "memcpy"
  ret : retOf st.data = Host.addrOf (k + L.ret)
  rsp : rspOf st.data = x.F - 8#64
  rdi : reg st.data .rdi = x.dst (i * x.K + j)
  rsi : reg st.data .rsi = x.src (i * x.K + j)
  rdx : reg st.data .rdx = BitVec.ofNat 64 (8 * x.pc)
  inn : PIn L x i j (i * x.K + j) st.data

/-- **After the last row.** -/
structure PFin (L : PieceSite) (x : PArgs) (d : MachineData) : Prop where
  rsp : reg d .rsp = x.F
  keep : ∀ r ∈ L.keep, reg d r = x.r0 r
  rl : ∀ p ∈ L.rl, reg d p.1 = x.rw p.2
  df : d.df = false
  mem : Copied x.d0 x.dst x.src (8 * x.pc) (x.Stk L.slots) (x.R * x.K) d.dmem

/-- The environment of a walk at RSP `F`: the frame's bytes and `memcpy`'s slot. -/
def frE [Kraken.Labels] (F : BitVec 64) (d : MachineData) (ret : BitVec 64) : Env :=
  { Env.ofMachine d [(F - 8#64, frN), (gotAddr "memcpy", 8)] (ret := ret) with roRegions := [1] }

end

public section

/-- `8` bytes into the frame region and an offset above RSP. -/
theorem fr_add (F : BitVec 64) (o : Nat) : F - 8#64 + BitVec.ofNat 64 (o + 8) = F + BitVec.ofNat 64 o := by
  rw [Nat.add_comm, ← NativeRustcX64.Sym.addr_add, BitVec.sub_add_cancel]

section
variable [Kraken.Labels] {x : PArgs} {sl rd : List Nat}

/-- `a ≤ b` on words, as the code's unsigned comparison gives it. -/
theorem ule_eval {E : Env} {a b : Sym} {m n : Nat} (hm : m < 2 ^ 64) (hn : n < 2 ^ 64)
    (ha : a.eval E = BitVec.ofNat 64 m) (hb : b.eval E = BitVec.ofNat 64 n) :
    (SBool.or (.cmp .ult .W64 a b) (.cmp .eq .W64 a b)).eval E = decide (m ≤ n) := by
  show ((SBool.cmp .ult .W64 a b).eval E || (SBool.cmp .eq .W64 a b).eval E) = _
  rw [ev_ult, ev_eq, ha, hb, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hn]
  by_cases h : m ≤ n
  · rw [decide_eq_true h, Bool.or_eq_true]
    rcases Nat.lt_or_eq_of_le h with h' | h'
    · exact .inl (decide_eq_true h')
    · exact .inr (decide_eq_true (congrArg _ h'))
  · rw [decide_eq_false h, decide_eq_false (by omega), Bool.false_or]
    refine decide_eq_false fun he ↦ ?_
    have := congrArg BitVec.toNat he
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hn] at this
    omega

theorem FOk.f8 (h : FOk x sl rd) : (x.F - 8#64).toNat = x.F.toNat - 8 := h.geo.nums.1

/-- A frame byte's address, as a number. -/
theorem FOk.fb (h : FOk x sl rd) {o : Nat} (ho : o < frN) :
    (x.F + BitVec.ofNat 64 o).toNat = x.F.toNat + o := by
  have := h.fnw
  exact toNat_add_ofNat _ _ (by unfold frN at *; omega)

/-- A frame word off the spills is off `Stk`. -/
theorem FOk.off_stk (h : FOk x sl rd) {o : Nat} (ho : o + 16 ≤ frN) (hsl : ∀ s ∈ sl, s + 16 ≤ frN)
    (hd : ∀ s ∈ sl, o + 8 ≤ s ∨ s + 8 ≤ o) : ∀ i < 8, ¬ x.Stk sl (x.F + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  intro i hi hp
  have hnw := h.fnw
  rw [NativeRustcX64.Sym.addr_add] at hp
  have e := h.fb (o := o + i) (by omega)
  rcases hp with hp | ⟨s, hs, hp⟩
  · rw [h.geo.stk_iff, e] at hp; omega
  · have hs1 := hsl s hs; have hs2 := hd s hs
    have e2 := h.fb (o := s) (by omega)
    rw [NativeRustcX64.Sym.inRange_iff (by omega), e, e2] at hp
    omega

/-- A frame word off the spills, with `n` pieces copied. -/
theorem FOk.rdAt (h : FOk x sl rd) {o : Nat} (hr : o ∈ rd) (ho : o + 16 ≤ frN) (hsl : ∀ s ∈ sl, s + 16 ≤ frN)
    (hd : ∀ s ∈ sl, o + 8 ≤ s ∨ s + 8 ≤ o) {n : Nat} (hn : n ≤ x.R * x.K) {d : DataMem}
    (hC : Copied x.d0 x.dst x.src (8 * x.pc) (x.Stk sl) n d) : Wd d (x.F + BitVec.ofNat 64 o) (x.rw o) :=
  (h.rd o hr).mono hC.same fun i hi hp ↦ hp.elim (fun ⟨q, hq, hin⟩ ↦ h.foff (o + i) (by unfold frN at ho; omega) q
    (by omega) (by rwa [NativeRustcX64.Sym.addr_add] at hin)) (h.off_stk ho hsl hd i hi)

/-- **The walk's environment is well-formed** with `n` pieces copied, and matches `frS`. -/
theorem FOk.env (h : FOk x sl rd) {n : Nat} (hn : n ≤ x.R * x.K) {d : MachineData}
    (hC : Copied x.d0 x.dst x.src (8 * x.pc) (x.Stk sl) n d.dmem) (hrsp : reg d .rsp = x.F) (ret : BitVec 64) :
    (frE x.F d ret).WFRo ∧ Match (frE x.F d ret) frS d := by
  have h8 := h.f8; have hro := h.geo.room; have hnw := h.fnw
  have hgot : Wd d.dmem (gotAddr "memcpy") (Kraken.Labels.label! "memcpy").toBitVec :=
    h.got.mono hC.same fun i hi hp ↦ hp.elim (fun ⟨q, hq, hin⟩ ↦ (h.goff i hi).2 q (by omega) hin) (h.goff i hi).1
  have hwf : (frE x.F d ret).WFRo := by
    refine Env.wf_of_ro ⟨⟨fun i hi ↦ hC.kept _ (h.fmap i hi), by
      show (x.F - 8#64).toNat + frN ≤ 2 ^ 64; omega⟩, ⟨hgot.mapped, h.gnw⟩, trivial⟩
      fun r r' b b' m m' hr hne h1 h2 ↦ ?_
    have hr' : r ∉ [1] := hr
    match r, h1 with
    | 0, h1 =>
      cases h1
      match r', h2 with
      | 0, _ => exact absurd rfl hne
      | 1, h2 => cases h2; exact h.gfr
      | _ + 2, h2 => cases h2
    | 1, _ => exact absurd (List.mem_singleton_self 1) hr'
    | _ + 2, h1 => cases h1
  refine ⟨hwf, ?_⟩
  have hm : Match (frE x.F d ret) (initRo [1] [frN, 8] [(.rsp, .ptr 0 8)] [("memcpy@GOTPCREL", 1)]) d := by
    refine match_ofMachine_ro (ro := [1]) ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
    refine hrsp.trans ?_
    show _ = x.F - 8#64 + BitVec.ofNat 64 8
    rw [BitVec.sub_add_cancel]
  exact { hm with
    known := fun w hw i hi ↦ by
      rw [List.mem_singleton.mp hw] at hi ⊢
      show d.dmem.get? (gotAddr "memcpy" + BitVec.ofNat 64 (0 + i)) = _
      rw [Nat.zero_add]
      exact hgot i hi
    vregs := hm.vregs }

/-- The frame's word at `o` in the walk's environment. -/
theorem fw_eval {d : MachineData} {ret v : BitVec 64} {o : Nat} (h : Wd d.dmem (x.F + BitVec.ofNat 64 o) v) :
    (PieceSite.fw o).eval (frE x.F d ret) = v := by
  refine load_of_wd ?_
  show Wd d.dmem (x.F - 8#64 + BitVec.ofNat 64 (o + 8)) v
  rw [fr_add]
  exact h

/-- A block that writes only the return address. -/
theorem FOk.withinCall (h : FOk x sl rd) {d d' : MachineData} {ret : BitVec 64} {S : SState}
    (hwf : (frE x.F d ret).WFRo) (hm : Match (frE x.F d ret) S d') (hw : writesWithin S [(0, 0, 8)] = true) :
    SameOutside d.dmem d'.dmem (CallStk x.F x.Sc) := by
  have h8 := h.f8; have hro := h.geo.room
  refine (hm.sameOutside_within hwf hw).mono fun p ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ ?_
  rw [List.mem_singleton] at hq
  subst hq
  cases hb
  dsimp only at h1 h2
  rw [h8] at h1 h2
  refine h.geo.stk_iff.mpr ?_
  omega

/-- **The bytes a block of the loop writes** are the calls' and the spills'. -/
theorem FOk.within (h : FOk x sl rd) (hsl : ∀ s ∈ sl, s + 16 ≤ frN) {d d' : MachineData} {ret : BitVec 64}
    {S : SState} (hwf : (frE x.F d ret).WFRo) (hm : Match (frE x.F d ret) S d') {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin S lim = true) (hl : ∀ p ∈ lim, p = (0, 0, 8) ∨ ∃ s ∈ sl, p = (0, s + 8, s + 16)) :
    SameOutside d.dmem d'.dmem (x.Stk sl) := by
  have h8 := h.f8; have hro := h.geo.room; have hnw := h.fnw
  refine (hm.sameOutside_within hwf hw).mono fun p ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ ?_
  rcases hl q hq with rfl | ⟨s, hs, rfl⟩ <;> cases hb <;> dsimp only at h1 h2 <;> rw [h8] at h1 h2
  · refine .inl (h.geo.stk_iff.mpr ?_)
    omega
  · have := hsl s hs
    have e := h.fb (o := s) (by omega)
    refine .inr ⟨s, hs, ?_⟩
    rw [NativeRustcX64.Sym.inRange_iff (by omega), e]
    omega

end

section
variable {L : PieceSite} {x : PArgs}

variable [Host] {code : List Directive} {k : Nat} (hp : Placed code k) (C : L.Code code) (hx : POk L x)

omit [Host] in
include C in
/-- `wellFormed`, as facts. -/
theorem wf_facts : (∀ s ∈ L.slots, s + 16 ≤ frN) ∧ (∀ o ∈ L.reads, o + 16 ≤ frN) ∧
    (∀ o ∈ L.reads, ∀ s ∈ L.slots, o + 8 ≤ s ∨ s + 8 ≤ o) ∧ (L.sRem + 8 ≤ L.sDst ∨ L.sDst + 8 ≤ L.sRem) ∧
    (L.sRem + 8 ≤ L.sSrc ∨ L.sSrc + 8 ≤ L.sRem) ∧ (L.sDst + 8 ≤ L.sSrc ∨ L.sSrc + 8 ≤ L.sDst) ∧
    ∀ r ∈ [L.iRem, L.dst, L.src] ++ L.callRegs, calleeSaved r = true := by
  have h := C.wf
  simp only [PieceSite.wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, and_assoc] at h
  exact h

theorem POk.row_le (_hx : POk L x) {i : Nat} (hi : i < x.R) : (i + 1) * x.K ≤ x.R * x.K :=
  Nat.mul_le_mul_right _ hi

include C hx in
/-- The words the loops read, with `n` pieces copied. -/
theorem POk.reads {n : Nat} (hn : n ≤ x.R * x.K) {d : MachineData}
    (hC : Copied x.d0 x.dst x.src (8 * x.pc) (x.Stk L.slots) n d.dmem) {o : Nat} (ho : o ∈ L.reads) (ret : BitVec 64) :
    (PieceSite.fw o).eval (frE x.F d ret) = x.rw o := by
  obtain ⟨h1, h2, h3, -⟩ := wf_facts C
  exact fw_eval (hx.toFOk.rdAt ho (h2 o ho) h1 (h3 o ho) hn hC)

omit [Host] in
/-- The registers over all rows, kept. -/
theorem PReg.trans {d d' : MachineData} (h : PReg L x d) (hk : ∀ r ∈ L.callRegs, reg d' r = reg d r) : PReg L x d' :=
  ⟨(hk _ (by simp [PieceSite.callRegs])).trans h.pc, (hk _ (by simp [PieceSite.callRegs])).trans h.by_,
    (hk _ (by simp [PieceSite.callRegs])).trans h.st,
    fun r hr ↦ (hk _ (List.mem_append_right _ hr)).trans (h.keep r hr)⟩

include hx in
/-- The offsets the loops count, below `2^64`. -/
theorem POk.nums : x.R * (x.K * x.pc) < 2 ^ 61 ∧ ∀ i ≤ x.R, i * (x.K * x.pc) ≤ x.R * (x.K * x.pc) := by
  have := hx.lt
  rw [Nat.mul_assoc] at this
  exact ⟨by omega, fun i hi ↦ Nat.mul_le_mul_right _ hi⟩

include hp C hx

/-- **A row's head**: to the call on its first piece. -/
theorem piece_head {i : Nat} {st : MachineState} (h : PRow L x i st.data) (hpc : st.pc = Host.addrOf (k + L.head)) :
    Eventually (step1 Host.exe) (PCall L x k i 0) st := by
  obtain ⟨w1, w2, w3, w4, w5, w6, w7⟩ := wf_facts C
  have hrow := hx.row_le h.lt
  have hle : i * x.K ≤ x.R * x.K := Nat.mul_le_mul_right _ (Nat.le_of_lt h.lt)
  have hq : i * x.K < x.R * x.K := by have := hx.kPos; rw [Nat.succ_mul] at hrow; omega
  let ret : BitVec 64 := (Host.addrOf (k + L.ret)).toBitVec
  obtain ⟨hwf, hm⟩ := hx.toFOk.env hle h.mem h.rsp ret
  refine walk_cases hp C.wH hwf (fun lf hlf ↦ ?_) hpc hm fun lf hlf st' ⟨hm', _, hpc'⟩ ↦ .done _ ?_
  · have := List.all_eq_true.mp C.okH lf hlf
    simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at this
    rw [this.1]; rfl
  have hok := List.all_eq_true.mp C.okH lf hlf
  simp only [PieceSite.callOk, PieceSite.spilled, Bool.and_eq_true, beq_iff_eq, and_assoc, List.all_eq_true,
    List.mem_range] at hok
  obtain ⟨hs, h1, h2, h3, h4, h5, h6, h7, h8, s1, s2, s3, hwr⟩ := hok
  rw [hs] at hpc'
  have hsl : ∀ {o : Nat} {r : Reg64}, o + 16 ≤ frN →
      (∀ u < 8, findWrite 0 (o + 8 + u) lf.S.mem = some (.reg r, u)) →
      Wd st'.data.dmem (x.F + BitVec.ofNat 64 o) (reg st.data r) := fun {o r} ho hu t ht ↦ by
    have hb := hm'.bytesAt_write (r := 0) (o := o + 8) (n := 8) (v := .reg r) rfl (by omega) hu t (by simp; omega)
    simp only [List.getElem_map, List.getElem_range] at hb
    rw [fr_add] at hb
    exact hb
  have hstk : SameOutside st.data.dmem st'.data.dmem (x.Stk L.slots) :=
    hx.toFOk.within w1 hwf hm' hwr fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr ⟨L.sRem, by simp [PieceSite.slots], rfl⟩
      · exact .inr ⟨L.sDst, by simp [PieceSite.slots], rfl⟩
      · exact .inr ⟨L.sSrc, by simp [PieceSite.slots], rfl⟩
  have hd0 : reg st.data L.dstH = x.dst (i * x.K + 0) := by
    rw [h.dstH, hx.dstE i h.lt 0 hx.kPos, Nat.zero_mul, Nat.add_zero]; rfl
  have hs0 : reg st.data L.srcH = x.src (i * x.K + 0) := by
    rw [h.srcH, hx.srcE _ (by omega), Nat.add_zero, Nat.mul_assoc]; rfl
  have hr := h.regs.trans (d' := st'.data) fun r hr ↦ hm'.regs r _ (h8 r hr)
  refine ⟨hpc'.1, hpc'.2, (hm'.regs _ _ h4).trans ?_, (hm'.regs _ _ h1).trans hd0, (hm'.regs _ _ h2).trans hs0,
    (hm'.regs _ _ h3).trans h.regs.by_, ⟨h.lt, hx.kPos, hr, ?_, (hm'.regs _ _ h5).trans hd0,
    (hm'.regs _ _ h6).trans hs0, hm'.df.trans h.df, ⟨h.rem ▸ hsl (w1 _ (by simp [PieceSite.slots])) s1,
      h.dstH ▸ hsl (w1 _ (by simp [PieceSite.slots])) s2, h.srcH ▸ hsl (w1 _ (by simp [PieceSite.slots])) s3⟩, ?_⟩⟩
  · show x.F - 8#64 + BitVec.ofInt 64 0 = _
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · rw [show reg st'.data L.iRem = _ from hm'.regs _ _ h7, ev_sub,
      hx.reads C hle h.mem (by simp [PieceSite.reads]) ret, hx.eW]
    show _ - reg st.data L.pc = _
    rw [h.regs.pc, show x.K * x.pc = (x.K - (0 + 1)) * x.pc + x.pc by
      have := hx.kPos
      rw [← Nat.succ_mul, show (x.K - (0 + 1)).succ = x.K by omega], BitVec.ofNat_add, BitVec.add_sub_cancel]
  · exact h.mem.frame hx.pieces hle hstk (hm'.kept_ro hwf)

omit hp in
/-- **A piece's call.** -/
theorem piece_ret (hcpy : MemcpySpec x.Sc) {i j : Nat} {st : MachineState} (h : PCall L x k i j st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + L.ret) ∧ reg st'.data .rsp = x.F ∧
      PIn L x i j (i * x.K + j + 1) st'.data) st := by
  obtain ⟨w1, w2, w3, w4, w5, w6, w7⟩ := wf_facts C
  have hin := h.inn
  have hrow := hx.row_le hin.lt
  have hjl := hin.jlt
  have hq : i * x.K + j < x.R * x.K := by rw [Nat.succ_mul] at hrow; omega
  refine piece_call hcpy hx.pieces hx.geo hq hin.mem h.pc h.ret h.rdi h.rsi h.rdx h.rsp hin.df
    fun st2 hpc2 hrsp2 hsv hdf2 hC2 _ hall ↦ .done _ ⟨hpc2, hrsp2, ?_⟩
  have hsv' : ∀ r ∈ [L.iRem, L.dst, L.src] ++ L.callRegs, reg st2.data r = reg st.data r := fun r hr ↦
    hsv r (w7 r hr)
  have hkw : ∀ {o : Nat} {v : BitVec 64}, o ∈ L.slots → Wd st.data.dmem (x.F + BitVec.ofNat 64 o) v →
      Wd st2.data.dmem (x.F + BitVec.ofNat 64 o) v := fun {o v} ho hw ↦ hw.mono hall fun t ht hp ↦ by
    have hs := w1 o ho
    unfold frN at hs
    rw [NativeRustcX64.Sym.addr_add] at hp
    rcases hp with hp | hp
    · exact hx.foff (o + t) (by omega) _ hq hp
    · rw [hx.geo.stk_iff, hx.toFOk.fb (o := o + t) (by unfold frN; omega)] at hp
      omega
  exact ⟨hin.lt, hin.jlt, hin.regs.trans fun r hr ↦ hsv' r (List.mem_append_right _ hr),
    (hsv' _ (by simp)).trans hin.iRem, (hsv' _ (by simp)).trans hin.dst, (hsv' _ (by simp)).trans hin.src, hdf2,
    ⟨hkw (by simp [PieceSite.slots]) hin.spill.rem, hkw (by simp [PieceSite.slots]) hin.spill.dst,
      hkw (by simp [PieceSite.slots]) hin.spill.src⟩, hC2⟩

/-- **After a call**: the call on the row's next piece, the next row's head, or the exit. -/
theorem piece_next {i j : Nat} {st : MachineState} (h : PIn L x i j (i * x.K + j + 1) st.data)
    (hrsp : reg st.data .rsp = x.F) (hpc : st.pc = Host.addrOf (k + L.ret)) :
    Eventually (step1 Host.exe) (fun st' ↦ PCall L x k i (j + 1) st' ∨
      (st'.pc = Host.addrOf (k + L.head) ∧ PRow L x (i + 1) st'.data) ∨
        (st'.pc = Host.addrOf (k + L.exit) ∧ PFin L x st'.data)) st := by
  obtain ⟨w1, w2, w3, w4, w5, w6, w7⟩ := wf_facts C
  obtain ⟨hWlt, hWm⟩ := hx.nums
  have hrow := hx.row_le h.lt
  have hi := h.lt; have hK := hx.kPos
  have hjl := h.jlt
  have hrow' : i * x.K + x.K ≤ x.R * x.K := by rw [← Nat.succ_mul]; exact hrow
  have hq : i * x.K + j + 1 ≤ x.R * x.K := by rw [Nat.succ_mul] at hrow; omega
  let ret : BitVec 64 := (Host.addrOf (k + L.ret)).toBitVec
  let E := frE x.F st.data ret
  obtain ⟨hwf, hm⟩ := hx.toFOk.env hq h.mem hrsp ret
  have hrd : ∀ o ∈ L.reads, (PieceSite.fw o).eval E = x.rw o := fun o ho ↦ hx.reads C hq h.mem ho ret
  have hW1 : x.K * x.pc ≤ x.R * (x.K * x.pc) := by have := hWm 1 (by omega); rwa [Nat.one_mul] at this
  have hpcle : x.pc ≤ x.K * x.pc := Nat.le_mul_of_pos_left _ hK
  have hleftW : (x.R - (i + 1)) * (x.K * x.pc) ≤ x.R * (x.K * x.pc) := hWm _ (by omega)
  have hleft : L.leftS.eval E = x.vRem (i + 1) := by
    unfold PieceSite.leftS
    rw [ev_sub, show (PieceSite.fw L.sRem).eval E = _ from fw_eval h.spill.rem,
      hrd _ (by simp [PieceSite.reads]), hx.eRW]
    unfold PArgs.vRem
    rw [show (x.R - i) * (x.K * x.pc) = (x.R - (i + 1)) * (x.K * x.pc) + x.K * x.pc by
      rw [show x.R - i = x.R - (i + 1) + 1 by omega, Nat.succ_mul], BitVec.ofNat_add, BitVec.add_sub_cancel]
  have hpiece : L.pieceC.eval E = decide (j + 1 < x.K) := by
    have hb : (x.K - (j + 1)) * x.pc ≤ x.K * x.pc := Nat.mul_le_mul_right _ (by omega)
    refine (ule_eval (E := E) (a := .reg L.pc) (b := .reg L.iRem) (m := x.pc) (n := (x.K - (j + 1)) * x.pc) (by omega)
      (by omega) h.regs.pc h.iRem).trans ?_
    have hP := hx.geo.pos
    refine decide_eq_decide.mpr ⟨fun hl ↦ Nat.lt_of_not_le fun hc ↦ ?_, fun hl ↦ Nat.le_mul_of_pos_left _ (by omega)⟩
    rw [show x.K - (j + 1) = 0 by omega, Nat.zero_mul] at hl
    omega
  have hrowC : L.rowC.eval E = decide (i + 1 < x.R) := by
    refine (ule_eval (m := x.K * x.pc) (n := (x.R - (i + 1)) * (x.K * x.pc)) (by omega) (by omega)
      ((hrd _ (by simp [PieceSite.reads])).trans hx.eRW) hleft).trans ?_
    have hP := hx.geo.pos
    have hKp : 0 < x.K * x.pc := Nat.mul_pos hK (by omega)
    refine decide_eq_decide.mpr ⟨fun hl ↦ Nat.lt_of_not_le fun hc ↦ ?_, fun hl ↦ Nat.le_mul_of_pos_left _ (by omega)⟩
    rw [show x.R - (i + 1) = 0 by omega, Nat.zero_mul] at hl
    omega
  refine walk_cases hp C.wR hwf (fun lf hlf ↦ ?_) hpc hm fun lf hlf st' ⟨hm', hc', hpc'⟩ ↦ .done _ ?_
  · have := List.all_eq_true.mp C.okR lf hlf
    simp only [Bool.and_eq_true, beq_iff_eq, and_assoc, Bool.or_eq_true] at this
    rcases this with h' | h'
    · rw [h'.2.1]; rfl
    · rcases h'.2.2.2.2.2.2.2 with h' | h' <;> rw [h'.2] <;> trivial
  have hok := List.all_eq_true.mp C.okR lf hlf
  simp only [Bool.or_eq_true (_ && _) (_ && _)] at hok
  rcases hok with hok | hok
  · simp only [PieceSite.callOk, Bool.and_eq_true, beq_iff_eq, and_assoc, List.all_eq_true] at hok
    obtain ⟨hc, hs, h1, h2, h3, h4, h5, h6, h7, h8, hwr⟩ := hok
    rw [hc] at hc'
    rw [hs] at hpc'
    have hj1 : j + 1 < x.K := of_decide_eq_true (hpiece.symm.trans hc'.1)
    have hd1 : (Sym.bin .add .W64 (.reg L.st) (.reg L.dst)).eval E = x.dst (i * x.K + (j + 1)) := by
      rw [ev_add]
      show reg st.data L.st + reg st.data L.dst = _
      rw [BitVec.add_comm, h.dst, h.regs.st, hx.dstE i hi j hjl, hx.dstE i hi (j + 1) hj1, NativeRustcX64.Sym.addr_add,
        Nat.succ_mul j,
        ← Nat.mul_add, Nat.add_assoc]
    have hs1 : (Sym.bin .add .W64 (.reg L.by_) (.reg L.src)).eval E = x.src (i * x.K + (j + 1)) := by
      rw [ev_add]
      show reg st.data L.by_ + reg st.data L.src = _
      rw [BitVec.add_comm, h.src, h.regs.by_, hx.srcE _ (by omega), hx.srcE (i * x.K + (j + 1)) (by omega),
        NativeRustcX64.Sym.addr_add,
        ← Nat.mul_add, ← Nat.succ_mul]
      rfl
    have hstk : SameOutside st.data.dmem st'.data.dmem (x.Stk L.slots) :=
      hx.toFOk.within w1 hwf hm' hwr fun p hp ↦ .inl (List.mem_singleton.mp hp)
    have hcs : SameOutside st.data.dmem st'.data.dmem (CallStk x.F x.Sc) :=
      hx.toFOk.withinCall hwf hm' hwr
    have hkw : ∀ {o : Nat} {v : BitVec 64}, o ∈ L.slots → Wd st.data.dmem (x.F + BitVec.ofNat 64 o) v →
        Wd st'.data.dmem (x.F + BitVec.ofNat 64 o) v := fun {o v} ho hw ↦ hw.mono hcs fun t ht hp ↦ by
      have hs := w1 o ho
      unfold frN at hs
      rw [NativeRustcX64.Sym.addr_add, hx.geo.stk_iff, hx.toFOk.fb (o := o + t) (by unfold frN; omega)] at hp
      omega
    have hr := h.regs.trans (d' := st'.data) fun r hr ↦ hm'.regs r _ (h8 r hr)
    refine .inl ⟨hpc'.1, hpc'.2, (hm'.regs _ _ h4).trans ?_, (hm'.regs _ _ h1).trans hd1, (hm'.regs _ _ h2).trans hs1,
      (hm'.regs _ _ h3).trans h.regs.by_, ⟨hi, hj1, hr, ?_, (hm'.regs _ _ h5).trans hd1, (hm'.regs _ _ h6).trans hs1,
      hm'.df.trans h.df, ⟨hkw (by simp [PieceSite.slots]) h.spill.rem, hkw (by simp [PieceSite.slots]) h.spill.dst,
        hkw (by simp [PieceSite.slots]) h.spill.src⟩, h.mem.frame hx.pieces hq hstk (hm'.kept_ro hwf)⟩⟩
    · show x.F - 8#64 + BitVec.ofInt 64 0 = _
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · rw [show reg st'.data L.iRem = _ from hm'.regs _ _ h7, ev_sub]
      show reg st.data L.iRem - reg st.data L.pc = _
      rw [h.iRem, h.regs.pc, show x.K - (j + 1) = x.K - (j + 1 + 1) + 1 by omega, Nat.succ_mul, BitVec.ofNat_add,
        BitVec.add_sub_cancel]
  · simp only [Bool.and_eq_true, beq_iff_eq, and_assoc, List.all_eq_true] at hok
    obtain ⟨hmem, h1, h2, h3, h4, h5, h6, h7⟩ := hok
    have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq_ro hwf hmem
    have hr := h.regs.trans (d' := st'.data) fun r hr ↦ hm'.regs r _ (h2 r hr)
    have hrsp' : reg st'.data .rsp = x.F := by
      refine (hm'.regs _ _ h1).trans ?_
      show x.F - 8#64 + BitVec.ofNat 64 8 = _
      rw [BitVec.sub_add_cancel]
    have hjK : L.pieceC.eval E = false → i * x.K + j + 1 = (i + 1) * x.K := fun he ↦ by
      have := of_decide_eq_false (hpiece.symm.trans he)
      rw [Nat.succ_mul i]; omega
    rcases Bool.or_eq_true _ _ |>.mp h7 with h7 | h7 <;> simp only [Bool.and_eq_true, beq_iff_eq] at h7
    · rw [h7.1] at hc'
      rw [h7.2] at hpc'
      have hl : i + 1 < x.R := of_decide_eq_true (hrowC.symm.trans hc'.1)
      refine .inr (.inl ⟨hpc', ⟨hl, hrsp', hr, (hm'.regs _ _ h3).trans hleft, ?_, ?_, hm'.df.trans h.df, ?_⟩⟩)
      · rw [show reg st'.data L.dstH = _ from hm'.regs _ _ h4, ev_add, BitVec.add_comm,
          show (PieceSite.fw L.sDst).eval E = _ from fw_eval h.spill.dst, hrd _ (by simp [PieceSite.reads]), hx.eST]
        unfold PArgs.vDst
        rw [NativeRustcX64.Sym.addr_add, ← Nat.mul_add, ← Nat.succ_mul]
      · rw [show reg st'.data L.srcH = _ from hm'.regs _ _ h5, ev_add, BitVec.add_comm,
          show (PieceSite.fw L.sSrc).eval E = _ from fw_eval h.spill.src, hrd _ (by simp [PieceSite.reads]), hx.eRB]
        unfold PArgs.vSrc
        rw [NativeRustcX64.Sym.addr_add, ← Nat.mul_add, ← Nat.succ_mul]
      · rw [hd, ← hjK hc'.2.1]; exact h.mem
    · rw [h7.1] at hc'
      rw [h7.2] at hpc'
      have hl : ¬ i + 1 < x.R := of_decide_eq_false (hrowC.symm.trans hc'.1)
      refine .inr (.inr ⟨hpc', hrsp', hr.keep, fun p hp ↦ (hm'.regs _ _ (h6 p hp)).trans (hrd _ ?_),
        hm'.df.trans h.df, ?_⟩)
      · exact List.mem_append_right _ (List.mem_map_of_mem hp)
      · rw [hd, show x.R = i + 1 by omega, ← hjK hc'.2.1]; exact h.mem

/-- **From a call** to the exit, `n` pieces to go. -/
theorem piece_calls (hcpy : MemcpySpec x.Sc) : ∀ (n i j : Nat) (st : MachineState), x.R * x.K - (i * x.K + j) ≤ n →
    PCall L x k i j st →
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + L.exit) ∧ PFin L x st'.data) st
  | 0, i, j, _, hn, h => by
    have h1 := hx.row_le h.inn.lt; have h2 := h.inn.jlt
    rw [Nat.succ_mul] at h1
    omega
  | n + 1, i, j, _, hn, h => by
    have h1 := hx.row_le h.inn.lt; have h2 := h.inn.jlt
    rw [Nat.succ_mul] at h1
    refine (piece_ret C hx hcpy h).bind fun st1 h' ↦ (piece_next hp C hx h'.2.2 h'.2.1 h'.1).bind fun st2 h'' ↦ ?_
    rcases h'' with h'' | h'' | h''
    · exact piece_calls hcpy n i (j + 1) st2 (by omega) h''
    · exact (piece_head hp C hx h''.2 h''.1).bind fun st3 h3 ↦
        piece_calls hcpy n (i + 1) 0 st3 (by rw [Nat.succ_mul i]; omega) h3
    · exact .done _ h''

/-- **A plain drain's loops** from the first row's head to the exit, every piece copied. -/
theorem piece_loop (hcpy : MemcpySpec x.Sc) {st : MachineState} (h : PRow L x 0 st.data)
    (hpc : st.pc = Host.addrOf (k + L.head)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + L.exit) ∧ PFin L x st'.data) st :=
  (piece_head hp C hx h hpc).bind fun st1 h1 ↦ piece_calls hp C hx hcpy _ 0 0 st1 (Nat.le_refl _) h1

end

end

end ProverX64V3Clmul.Ntt.Gathered
