module

public import ProverX64V3Clmul.Ntt.GatheredRun.StreamWalks
public import ProverX64V3Clmul.Ntt.GatheredRun.LoopHead
public import ProverAsm.Witness.X64.Lanes.Tpl
import all ProverX64V3Clmul.Ntt.GatheredRun.StreamWalks
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s task closure: its two streamed copies

`streamA` and `streamB` run a copy from the head of its loop over rows to the end of the block (976). A row is 8 lines
of 64 bytes, and `R` rows lie one after the other in the group. Line `k` of row `i` goes to the byte `8 (i I + k J)` of
the window's part at RDX: `I` words from row to row, `J` words from line to line.

- `Lines`: what a copy asks of its `n` lines. The lines of the window share no byte with each other, with the group,
  with the pass, or with `Off` (the frame). For `vmovntdq` each line of the window is also on 32 bytes (`hal`).
- `Moved d0 d c`: the first `c` lines are copied, and no other byte changed since `d0`.
- `line_run`: one line. `lines_run`: the lines of a row. `rowA`, `rowB`: one row.
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

set_option Elab.async false

@[expose] public section

/-- **What a copy asks of its `n` lines**: line `c` goes from `s + 64 c` to `dst c`. -/
structure Lines (d0 : DataMem) (dst : Nat → BitVec 64) (s pass : BitVec 64) (n J : Nat) (Off Rd Wr : BitVec 64 → Prop) :
    Prop where
  dnw : ∀ c < n, NoWrap (dst c) 64
  dmap : ∀ c < n, Mapped d0 (dst c) 64
  sep : ∀ c < n, ∀ c' < n, c' ≠ c → ∀ q, InRange (dst c') 64 q → ¬ InRange (dst c) 64 q
  snw : NoWrap s (64 * n)
  smap : Mapped d0 s (64 * n)
  pnw : NoWrap pass 193
  pmap : Mapped d0 pass 193
  apart : ∀ c < n, ∀ q, InRange (dst c) 64 q → ¬ InRange s (64 * n) q ∧ ¬ InRange pass 193 q ∧ ¬ Off q
  stride : WordAt d0 (pass + BitVec.ofNat 64 184) 8 J
  acc : ∀ c < n, ∀ q, InRange (dst c) 64 q → Rd q ∧ Wr q
  read : ∀ q, InRange s (64 * n) q ∨ InRange pass 193 q ∨ Off q → Rd q

/-- **The first `c` lines are copied**, from the memory `d0` to `d`. -/
structure Moved (d0 d : DataMem) (dst : Nat → BitVec 64) (s : BitVec 64) (c : Nat) : Prop where
  done : ∀ c' < c, ∀ j < 64, d.get? (dst c' + BitVec.ofNat 64 j) = d0.get? (s + BitVec.ofNat 64 (64 * c' + j))
  same : SameOutside d0 d fun q => ∃ c' < c, InRange (dst c') 64 q
  kept : Kept d0 d

/-- **At line `c`**, line `k` of its row, the row's end at the line `e`. `rv` has the registers that the loop does not
change. -/
structure LineAt (d0 : DataMem) (dst : Nat → BitVec 64) (s : BitVec 64) (e c k : Nat) (rv : Reg64 → BitVec 64)
    (m : MachineData) : Prop where
  regs : ∀ r, [Reg64.rbx, .r9, .r11, .r14].contains r = false → reg m r = rv r
  r9 : reg m .r9 = s + BitVec.ofNat 64 (64 * c)
  r11 : reg m .r11 = BitVec.ofNat 64 k
  stop : rv .rdi = s + BitVec.ofNat 64 (64 * e)
  df : m.df = false
  mem : Moved d0 m.dmem dst s c

/-- **At row `i` of `R`**: the words left in RAX by eights, a row's lines in RCX and its bytes in RSI, the window's part
in RDX. `str` states where the row's stride is. -/
structure RowAt (d0 : DataMem) (dst : Nat → BitVec 64) (s pass base sp : BitVec 64) (R i : Nat)
    (str : MachineData → Prop) (m : MachineData) : Prop where
  rsp : rspOf m = sp
  r15 : reg m .r15 = pass
  rcx : reg m .rcx = 8#64
  rsi : reg m .rsi = 512#64
  rdx : reg m .rdx = base
  rdi : reg m .rdi = s + BitVec.ofNat 64 (64 * (8 * i))
  r8 : reg m .r8 = BitVec.ofNat 64 i
  rax : reg m .rax = BitVec.ofNat 64 (8 * (R - i))
  df : m.df = false
  str : str m
  mem : Moved d0 m.dmem dst s (8 * i)

/-- **After a copy** of `R` rows, at the end of the block (976). -/
structure Streamed [Host] (k : Nat) (d0 : DataMem) (dst : Nat → BitVec 64) (s pass sp : BitVec 64) (R : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 976)
  rsp : rspOf st.data = sp
  r15 : reg st.data .r15 = pass
  df : st.data.df = false
  mem : Moved d0 st.data.dmem dst s (8 * R)

/-- Where line `c` of a group goes: line `c % 8` of row `c / 8`. -/
def lineDst (base : BitVec 64) (I J c : Nat) : BitVec 64 :=
  base + BitVec.ofNat 64 (8 * (c / 8 * I)) + BitVec.ofNat 64 (8 * (c % 8 * J))

/-- The environment of a line. -/
def envL (dst s pass : BitVec 64) (d : MachineData) : Env :=
  { Env.ofMachine d [(dst, 64), (s, 64), (pass, 193)] with roRegions := [1, 2] }

/-- The environment of code that touches no memory. -/
def envZ (d : MachineData) : Env := { Env.ofMachine d [] with roRegions := [] }

/-- The environment of the head of a row of `B`: the frame, read. -/
def envR (b : BitVec 64) (d : MachineData) : Env := { Env.ofMachine d [(b, 520)] with roRegions := [0] }

end

public section

variable {d0 : DataMem} {dst : Nat → BitVec 64} {s pass base sp : BitVec 64} {n J : Nat} {Off Rd Wr : BitVec 64 → Prop}

/-! ## The memory of a copy -/

/-- `Lines` with fewer bytes off the lines. -/
theorem Lines.mono {Off' : BitVec 64 → Prop} (L : Lines d0 dst s pass n J Off Rd Wr) (h : ∀ q, Off' q → Off q) :
    Lines d0 dst s pass n J Off' Rd Wr :=
  { L with
    apart := fun c hc q hq => ⟨(L.apart c hc q hq).1, (L.apart c hc q hq).2.1,
      fun hq' => (L.apart c hc q hq).2.2 (h q hq')⟩
    read := fun q hq => L.read q (hq.imp_right fun hq => hq.imp_right (h q)) }

theorem Moved.zero (d0 : DataMem) (dst : Nat → BitVec 64) (s : BitVec 64) : Moved d0 d0 dst s 0 :=
  ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ => rfl, fun _ h => h⟩

/-- A byte that no line of the window holds is as at the start. -/
theorem Moved.off (L : Lines d0 dst s pass n J Off Rd Wr) {d : DataMem} {c : Nat} (h : Moved d0 d dst s c) (hc : c ≤ n)
    {q : BitVec 64} (hq : InRange s (64 * n) q ∨ InRange pass 193 q ∨ Off q) : d.get? q = d0.get? q :=
  h.same q fun ⟨c', hc', hin⟩ => by
    obtain ⟨h1, h2, h3⟩ := L.apart c' (by omega) q hin
    exact hq.elim h1 fun hq => hq.elim h2 h3

/-- **One line more.** -/
theorem Moved.next (L : Lines d0 dst s pass n J Off Rd Wr) {d d' : DataMem} {c : Nat} (hc : c < n)
    (h : Moved d0 d dst s c)
    (hb : ∀ j < 64, d'.get? (dst c + BitVec.ofNat 64 j) = d.get? (s + BitVec.ofNat 64 (64 * c + j)))
    (hs : SameOutside d d' (InRange (dst c) 64)) (hk : Kept d d') : Moved d0 d' dst s (c + 1) := by
  refine ⟨fun c' hc' j hj => ?_, fun q hq => ?_, fun q hq => hk q (h.kept q hq)⟩
  · by_cases e : c' = c
    · subst e
      exact (hb j hj).trans (h.off L (Nat.le_of_lt hc) (.inl (ProverAsm.Runtime.inRange_ofLt (by omega))))
    · exact (hs _ (L.sep c hc c' (by omega) e _ (ProverAsm.Runtime.inRange_ofLt hj))).trans (h.done c' (by omega) j hj)
  · exact (hs q fun h' => hq ⟨c, Nat.lt_succ_self c, h'⟩).trans
      (h.same q fun ⟨c', hc', h'⟩ => hq ⟨c', Nat.lt_succ_of_lt hc', h'⟩)

/-! ## Walks and their registers -/

theorem keepsRegs_get {l : List Reg64} {S : SState} (h : keepsRegs l S = true) {r : Reg64} (hr : l.contains r = false) :
    S.reg r = some (.reg r) := by
  have h1 := List.all_eq_true.mp h r (mem_allRegs r)
  rw [hr, Bool.false_or] at h1
  exact of_decide_eq_true h1

theorem wfZ (d : MachineData) : (envZ d).WFRo :=
  Env.wf_of_ro trivial fun r _ _ _ _ _ _ _ hr _ => by simp [envZ, Env.ofMachine] at hr

theorem matchZ [Kraken.Labels] (d : MachineData) : Match (envZ d) (initRo [] []) d :=
  match_ofMachine_ro trivial trivial trivial trivial trivial

/-- Two multiples of 64 bytes from an address are equal only as numbers. -/
theorem add_eq_iff {a b : Nat} (s : BitVec 64) (ha : 0 < a) (hb : 0 < b) (ha' : a ≤ 2 ^ 64) (hb' : b ≤ 2 ^ 64) :
    s + BitVec.ofNat 64 a = s + BitVec.ofNat 64 b ↔ a = b := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have h1 := congrArg BitVec.toNat ((BitVec.add_right_inj s).mp h)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h1
  omega

section
variable [Host] {k : Nat}

/-- **One line**: 64 bytes to the window, then the next line or the row's end. -/
theorem line_run (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) {head out : Nat} {S' : SState}
    (hw : run ProverX64V3Clmul.Ntt.RunClosure0.code jtS cutsS head sLine =
      some [⟨[(cLine, true)], S', .at head⟩, ⟨[(cLine, false)], S', .at out⟩]) (hS : lineOk S' = true)
    (L : Lines d0 dst s pass n J Off Rd Wr) (hal : ∀ c < n, (dst c).toNat % 32 = 0) {e c q : Nat}
    {rv : Reg64 → BitVec 64} {st : MachineState} (hc : c < e)
    (he : e ≤ n) (hpc : st.pc = Host.addrOf (k + head)) (hps : rv .r15 = pass)
    (hd : dst c = rv .r10 + BitVec.ofNat 64 (8 * (q * J))) (A : LineAt d0 dst s e c q rv st.data) :
    Eventually (step1Acc Rd Wr Host.exe) (fun s' => LineAt d0 dst s e (c + 1) (q + 1) rv s'.data ∧
      (c + 1 < e → s'.pc = Host.addrOf (k + head)) ∧ (c + 1 = e → s'.pc = Host.addrOf (k + out))) st := by
  simp only [lineOk, Bool.and_eq_true] at hS
  obtain ⟨⟨⟨⟨⟨g9, g11⟩, g15⟩, gk⟩, gw⟩, gb⟩ := hS
  have g9 := of_decide_eq_true g9
  have g11 := of_decide_eq_true g11
  have g15 := of_decide_eq_true g15
  have hcn : c < n := by omega
  have hsn : s.toNat + 64 * n ≤ 2 ^ 64 := L.snw
  have hr10 : reg st.data .r10 = rv .r10 := A.regs .r10 rfl
  have hr15 : reg st.data .r15 = pass := (A.regs .r15 rfl).trans hps
  have hrdi : reg st.data .rdi = s + BitVec.ofNat 64 (64 * e) := (A.regs .rdi rfl).trans A.stop
  -- the group's line, in the group
  have hsrc : ∀ j < 64, InRange s (64 * n) (s + BitVec.ofNat 64 (64 * c) + BitVec.ofNat 64 j) := fun j hj => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ProverAsm.Runtime.inRange_ofLt (by omega)
  have hsnw : NoWrap (s + BitVec.ofNat 64 (64 * c)) 64 := by
    unfold NoWrap
    rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
    omega
  have hmap : ∀ {q : BitVec 64}, (d0.get? q).isSome → (st.data.dmem.get? q).isSome := fun h => A.mem.kept _ h
  have hsm : ∀ j < 64, (d0.get? (s + BitVec.ofNat 64 (64 * c) + BitVec.ofNat 64 j)).isSome := fun j hj => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact L.smap _ (by omega)
  have hwf : (envL (dst c) (s + BitVec.ofNat 64 (64 * c)) pass st.data).WFRo := by
    refine Env.wf_of_ro ⟨⟨fun j hj => hmap (L.dmap c hcn j hj), L.dnw c hcn⟩, ⟨fun j hj => hmap (hsm j hj), hsnw⟩,
      ⟨fun j hj => hmap (L.pmap j hj), L.pnw⟩, trivial⟩ fun r r' x x' m m' hr hne h1 h2 => ?_
    have h3 : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
    have h3' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    obtain rfl : r = 0 := by
      rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
      · rfl
      · exact absurd List.mem_cons_self hr
      · exact absurd (List.mem_cons_of_mem _ List.mem_cons_self) hr
    rcases (show r' = 1 ∨ r' = 2 by omega) with rfl | rfl
    · cases h1
      cases h2
      exact ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun j hj hin =>
        (L.apart c hcn _ hin).1 (hsrc j hj)
    · cases h1
      cases h2
      exact ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun j hj hin =>
        (L.apart c hcn _ hin).2.1 (ProverAsm.Runtime.inRange_ofLt hj)
  have hJ : (envL (dst c) (s + BitVec.ofNat 64 (64 * c)) pass st.data).load 2 184 8 = BitVec.ofNat 64 J :=
    ProverX64V3Clmul.Trace.eval_load (L.stride.of_agree fun i hi => A.mem.off L (Nat.le_of_lt hcn) (.inr (.inl (by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact ProverAsm.Runtime.inRange_ofLt (by omega)))))
  -- the line's address in the window
  have hline : lineS.eval (envL (dst c) (s + BitVec.ofNat 64 (64 * c)) pass st.data) = dst c := by
    show BinOp.apply .add .W64 (reg st.data .r10) (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (reg st.data .r11)
      ((envL (dst c) (s + BitVec.ofNat 64 (64 * c)) pass st.data).load 2 184 8)) (BitVec.ofNat 64 8)) = _
    rw [ProverX64V3Clmul.Trace.add_apply, hr10, A.r11, hJ, hd]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_mul, ← BitVec.ofNat_mul, Nat.mul_comm (q * J) 8]
  have hm0 : Match (envL (dst c) (s + BitVec.ofNat 64 (64 * c)) pass st.data) sLine st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial
      ⟨ProverAsm.Witness.X64.Lanes.align_bound (r := 0) (k := 5) (by decide) (hal c hcn), trivial⟩ ⟨?_, ?_, trivial⟩
    · show reg st.data .r9 = s + BitVec.ofNat 64 (64 * c) + BitVec.ofInt 64 0
      rw [A.r9, ProverX64V3Clmul.Trace.add_ofInt_zero]
    · show reg st.data .r15 = pass + BitVec.ofInt 64 0
      rw [hr15, ProverX64V3Clmul.Trace.add_ofInt_zero]
    · show lineS.eval (envL (dst c) (s + BitVec.ofNat 64 (64 * c)) pass st.data) = dst c + BitVec.ofInt 64 0
      rw [hline, ProverX64V3Clmul.Trace.add_ofInt_zero]
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 32)
        (lineS.eval (envL (dst c) (s + BitVec.ofNat 64 (64 * c)) pass st.data)) = dst c + BitVec.ofInt 64 32
      rw [ProverX64V3Clmul.Trace.add_apply, hline, BitVec.add_comm]
      rfl
  have h9 : s + BitVec.ofNat 64 (64 * c) + BitVec.ofInt 64 64 = s + BitVec.ofNat 64 (64 * (c + 1)) := by
    show s + BitVec.ofNat 64 (64 * c) + BitVec.ofNat 64 64 = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]
  -- the test of the row's end
  have hcond : ∀ b, cLine.eval (envL (dst c) (s + BitVec.ofNat 64 (64 * c)) pass st.data) = b →
      (b = true ↔ c + 1 ≠ e) := fun b hb => by
    have e1 : cLine.eval (envL (dst c) (s + BitVec.ofNat 64 (64 * c)) pass st.data) =
        !(low .W64 (s + BitVec.ofNat 64 (64 * c) + BitVec.ofInt 64 64) == low .W64 (reg st.data .rdi)) := rfl
    rw [e1, low_W64, low_W64, h9, hrdi] at hb
    rw [← hb, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq,
      add_eq_iff (a := 64 * (c + 1)) (b := 64 * e) s (by omega) (by omega) (by omega) (by omega)]
    omega
  -- a leaf
  have fin : ∀ s' : MachineState, Match (envL (dst c) (s + BitVec.ofNat 64 (64 * c)) pass st.data) S' s'.data →
      LineAt d0 dst s e (c + 1) (q + 1) rv s'.data := fun s' hm => by
    refine ⟨fun r hr => ?_, (hm.regs .r9 _ g9).trans h9, ?_, A.stop, hm.df.trans A.df, A.mem.next L hcn ?_ ?_
      (hm.kept_ro hwf)⟩
    · by_cases h15 : r = .r15
      · subst h15
        refine (hm.regs .r15 _ g15).trans ?_
        show pass + BitVec.ofInt 64 0 = _
        rw [ProverX64V3Clmul.Trace.add_ofInt_zero, hps]
      · refine (hm.regs r _ (keepsRegs_get gk ?_)).trans (A.regs r hr)
        revert hr h15
        cases r <;> decide
    · refine (hm.regs .r11 _ g11).trans ?_
      show BinOp.apply .add .W64 (reg st.data .r11) (BitVec.ofNat 64 1) = _
      rw [ProverX64V3Clmul.Trace.add_apply, A.r11, ← BitVec.ofNat_add]
    · intro j hj
      have h := hm.mem 0 (dst c) 64 rfl j hj
      unfold memByte at h
      rw [of_decide_eq_true (List.all_eq_true.mp gb j (List.mem_range.mpr hj))] at h
      have h2 : s'.data.dmem.get? (dst c + BitVec.ofNat 64 j) =
        some (Sym.byteOf ((envL (dst c) (s + BitVec.ofNat 64 (64 * c)) pass st.data).load 1 (8 * (j / 8)) 8)
          (j % 8)) := h
      rw [byteOf_load (by omega) (by decide), show 8 * (j / 8) + j % 8 = j by omega] at h2
      have h4 : s'.data.dmem.get? (dst c + BitVec.ofNat 64 j) =
        some ((st.data.dmem.get? (s + BitVec.ofNat 64 (64 * c) + BitVec.ofNat 64 j)).getD 0) := h2
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hmap (hsm j hj))
      have h5 : st.data.dmem.get? (s + BitVec.ofNat 64 (64 * c + j)) = some v := by
        rw [BitVec.ofNat_add, ← BitVec.add_assoc]
        exact hv
      exact h4.trans ((congrArg (fun o : Option UInt8 => some (o.getD 0)) hv).trans h5.symm)
    · intro p hp
      refine ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf gw fun r hr b sz hb hin => hp ?_
      obtain rfl := List.mem_singleton.mp hr
      cases hb
      exact hin
  refine walk_thenAcc hk hw hwf ⟨trivial, trivial, trivial⟩ (fun r b m hb i hi => ?_) (fun r b m hb hr i hi => ?_)
    hpc hm0 ⟨?_, ?_, trivial⟩
  · rcases r with _ | _ | _ | r
    · cases hb
      exact (L.acc c hcn _ (ProverAsm.Runtime.inRange_ofLt hi)).1
    · cases hb
      exact L.read _ (.inl (hsrc i hi))
    · cases hb
      exact L.read _ (.inr (.inl (ProverAsm.Runtime.inRange_ofLt hi)))
    · simp [envL, Env.ofMachine] at hb
  · rcases r with _ | _ | _ | r
    · cases hb
      exact (L.acc c hcn _ (ProverAsm.Runtime.inRange_ofLt hi)).2
    · exact absurd List.mem_cons_self hr
    · exact absurd (List.mem_cons_of_mem _ List.mem_cons_self) hr
    · simp [envL, Env.ofMachine] at hb
  · rintro s' ⟨hm, hcs, hpc'⟩
    exact .done _ ⟨fin s' hm, fun _ => hpc', fun h => absurd h ((hcond _ hcs.1).mp rfl)⟩
  · rintro s' ⟨hm, hcs, hpc'⟩
    refine .done _ ⟨fin s' hm, fun h => ?_, fun _ => hpc'⟩
    exact absurd ((hcond _ hcs.1).mpr (Nat.ne_of_lt h)) Bool.false_ne_true

/-- **The lines of a row**, from its line `q`. -/
theorem lines_run (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) {head out : Nat} {S' : SState}
    (hw : run ProverX64V3Clmul.Ntt.RunClosure0.code jtS cutsS head sLine =
      some [⟨[(cLine, true)], S', .at head⟩, ⟨[(cLine, false)], S', .at out⟩]) (hS : lineOk S' = true)
    (L : Lines d0 dst s pass n J Off Rd Wr) (hal : ∀ c < n, (dst c).toNat % 32 = 0) {a e : Nat}
    {rv : Reg64 → BitVec 64} (he : e ≤ n) (hps : rv .r15 = pass)
    (hd : ∀ q, a + q < e → dst (a + q) = rv .r10 + BitVec.ofNat 64 (8 * (q * J))) :
    ∀ (r q : Nat) (st : MachineState), a + q + (r + 1) = e → st.pc = Host.addrOf (k + head) →
      LineAt d0 dst s e (a + q) q rv st.data → Eventually (step1Acc Rd Wr Host.exe) (fun s' =>
        s'.pc = Host.addrOf (k + out) ∧ LineAt d0 dst s e e (e - a) rv s'.data) st
  | 0, q, st, hr, hpc, A => by
    refine (line_run hk hw hS L hal (by omega) he hpc hps (hd q (by omega)) A).monoR fun s' ⟨A', _, h⟩ =>
      ⟨h (by omega), ?_⟩
    rwa [show a + q + 1 = e by omega, show q + 1 = e - a by omega] at A'
  | r + 1, q, st, hr, hpc, A =>
    (line_run hk hw hS L hal (by omega) he hpc hps (hd q (by omega)) A).bindR fun s' ⟨A', h, _⟩ =>
      lines_run hk hw hS L hal he hps hd r (q + 1) s' (by omega) (h (by omega)) A'

/-! ## The rows -/

omit [Host] in
/-- The first line of row `i`, and the lines after it. -/
theorem lineDst_row (base : BitVec 64) (I J i : Nat) {q : Nat} (hq : q < 8) : lineDst base I J (8 * i + q) =
    base + BitVec.ofNat 64 (8 * (i * I)) + BitVec.ofNat 64 (8 * (q * J)) := by
  unfold lineDst
  rw [show (8 * i + q) / 8 = i by omega, show (8 * i + q) % 8 = q by omega]

omit [Host] in
/-- The row's address, as the code computes it. -/
theorem row_eval (base : BitVec 64) (i I : Nat) :
    BinOp.apply .add .W64 base (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 I))
      (BitVec.ofNat 64 8)) = base + BitVec.ofNat 64 (8 * (i * I)) := by
  rw [ProverX64V3Clmul.Trace.add_apply]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_mul, Nat.mul_comm (i * I) 8]

/-- **The test of the last row**: with `8 (R - i)` words left before the row, there is another row if `i + 1 < R`. -/
theorem row_cond {d : MachineData} {R i : Nat} (hi : i < R) (hR : 8 * R < 2 ^ 64) (hc : reg d .rcx = 8#64)
    (ha : reg d .rax = BitVec.ofNat 64 (8 * (R - i))) :
    leftS.eval (envZ d) = BitVec.ofNat 64 (8 * (R - (i + 1))) ∧ (cRow.eval (envZ d) = true ↔ i + 1 < R) := by
  have hl : leftS.eval (envZ d) = BitVec.ofNat 64 (8 * (R - (i + 1))) := by
    show BinOp.apply .sub .W64 (reg d .rax) (reg d .rcx) = _
    rw [ha, hc]
    simp only [BinOp.apply, low_W64, ext_W64]
    change BitVec.ofNat 64 (8 * (R - i)) - 8#64 = _
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  refine ⟨hl, ?_⟩
  have e : cRow.eval (envZ d) = ((low .W64 (reg d .rcx)).ult (low .W64 (leftS.eval (envZ d))) ||
    low .W64 (reg d .rcx) == low .W64 (leftS.eval (envZ d))) := rfl
  rw [e, low_W64, low_W64, hl, hc, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro (h | h)
    · have h1 : (8#64).toNat < (BitVec.ofNat 64 (8 * (R - (i + 1)))).toNat := of_decide_eq_true h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h1
      omega
    · have h1 := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h1
      omega
  · intro h
    by_cases h2 : 8 * (R - (i + 1)) = 8
    · exact .inr (by rw [h2])
    · refine .inl (decide_eq_true ?_)
      show (8#64).toNat < (BitVec.ofNat 64 (8 * (R - (i + 1)))).toNat
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega

/-- **After a row's lines, to the next row or to the end of the block.** -/
theorem row_end (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) {head out : Nat} {S' : SState}
    (hw : run ProverX64V3Clmul.Ntt.RunClosure0.code jtS cutsS out (initRo [] []) =
      some [⟨[(cRow, true)], S', .at head⟩, ⟨[(cRow, false)], S', .at 976⟩]) (hS : endOk S' = true)
    {R i : Nat} (hi : i < R) (hR : 8 * R < 2 ^ 64) {st : MachineState} (hpc : st.pc = Host.addrOf (k + out))
    (hc : reg st.data .rcx = 8#64) (ha : reg st.data .rax = BitVec.ofNat 64 (8 * (R - i)))
    (h8 : reg st.data .r8 = BitVec.ofNat 64 i) :
    Eventually (step1Acc Rd Wr Host.exe) (fun s' => Match (envZ st.data) S' s'.data ∧
      (∀ q, s'.data.dmem.get? q = st.data.dmem.get? q) ∧ reg s'.data .rax = BitVec.ofNat 64 (8 * (R - (i + 1))) ∧
      reg s'.data .r8 = BitVec.ofNat 64 (i + 1) ∧ (i + 1 < R → s'.pc = Host.addrOf (k + head)) ∧
      (¬ i + 1 < R → s'.pc = Host.addrOf (k + 976))) st := by
  simp only [endOk, Bool.and_eq_true] at hS
  obtain ⟨⟨g1, g2⟩, gw⟩ := hS
  have g1 := of_decide_eq_true g1
  have g2 := of_decide_eq_true g2
  obtain ⟨hl, hcd⟩ := row_cond hi hR hc ha
  have fin : ∀ s' : MachineState, Match (envZ st.data) S' s'.data →
      (∀ q, s'.data.dmem.get? q = st.data.dmem.get? q) ∧ reg s'.data .rax = BitVec.ofNat 64 (8 * (R - (i + 1))) ∧
        reg s'.data .r8 = BitVec.ofNat 64 (i + 1) := fun s' hm => by
    refine ⟨fun q => ProverX64V3Clmul.Trace.get?_of_unwritten hm (wfZ _) gw fun r hr => absurd hr List.not_mem_nil,
      (hm.regs .rax _ g1).trans hl, (hm.regs .r8 _ g2).trans ?_⟩
    show BinOp.apply .add .W64 (reg st.data .r8) (BitVec.ofNat 64 1) = _
    rw [ProverX64V3Clmul.Trace.add_apply, h8, ← BitVec.ofNat_add]
  refine walk_thenAcc hk hw (wfZ st.data) ⟨trivial, trivial, trivial⟩ (fun r b m hb => ?_) (fun r b m hb => ?_) hpc
    (matchZ st.data) ⟨?_, ?_, trivial⟩
  · simp [envZ, Env.ofMachine] at hb
  · simp [envZ, Env.ofMachine] at hb
  · rintro s' ⟨hm, hcs, hpc'⟩
    obtain ⟨f1, f2, f3⟩ := fin s' hm
    exact .done _ ⟨hm, f1, f2, f3, fun _ => hpc', fun h => absurd (hcd.mp hcs.1) h⟩
  · rintro s' ⟨hm, hcs, hpc'⟩
    obtain ⟨f1, f2, f3⟩ := fin s' hm
    have hcs' : cRow.eval (envZ st.data) = false := hcs.1
    exact .done _ ⟨hm, f1, f2, f3, fun h => absurd (hcs'.symm.trans (hcd.mpr h)) Bool.false_ne_true, fun _ => hpc'⟩

omit [Host] in
/-- Moves carry over to a memory with the same bytes. -/
theorem Moved.congr {d d' : DataMem} {c : Nat} (h : Moved d0 d dst s c) (e : ∀ q, d'.get? q = d.get? q) :
    Moved d0 d' dst s c :=
  ⟨fun c' hc' j hj => (e _).trans (h.done c' hc' j hj), fun q hq => (e q).trans (h.same q hq), fun q hq => by
    rw [e]
    exact h.kept q hq⟩

omit [Host] in
/-- The end of a row, eight lines after its head. -/
theorem row_stop {m : MachineData} {i : Nat} (hsi : reg m .rsi = 512#64)
    (hdi : reg m .rdi = s + BitVec.ofNat 64 (64 * (8 * i))) :
    BinOp.apply .add .W64 (reg m .rsi) (reg m .rdi) = s + BitVec.ofNat 64 (64 * (8 * (i + 1))) := by
  rw [ProverX64V3Clmul.Trace.add_apply, hsi, hdi, BitVec.add_comm, BitVec.add_assoc,
    show (512#64 : BitVec 64) = BitVec.ofNat 64 512 from rfl, ← BitVec.ofNat_add,
    show 64 * (8 * i) + 512 = 64 * (8 * (i + 1)) by omega]

/-- **A row of `A`**, the copy from the scratch: the stride in R11. -/
theorem rowA (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) {R I i : Nat}
    (L : Lines d0 (lineDst base I J) s pass (8 * R) J Off Rd Wr)
    (hal : ∀ c < 8 * R, (lineDst base I J c).toNat % 32 = 0) (hi : i < R) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 1319))
    (A : RowAt d0 (lineDst base I J) s pass base sp R i (fun m => reg m .r11 = BitVec.ofNat 64 I) st.data) :
    Eventually (step1Acc Rd Wr Host.exe) (fun s' =>
      RowAt d0 (lineDst base I J) s pass base sp R (i + 1) (fun m => reg m .r11 = BitVec.ofNat 64 I) s'.data ∧
        (i + 1 < R → s'.pc = Host.addrOf (k + 1319)) ∧ (¬ i + 1 < R → s'.pc = Host.addrOf (k + 976))) st := by
  have hsn : s.toNat + 64 * (8 * R) ≤ 2 ^ 64 := L.snw
  obtain ⟨go, g12, gk⟩ := wAo_ok
  simp only [rowOk, Bool.and_eq_true] at go
  obtain ⟨⟨⟨⟨g9, gdi⟩, g10⟩, g11⟩, gw⟩ := go
  have g9 := of_decide_eq_true g9
  have gdi := of_decide_eq_true gdi
  have g10 := of_decide_eq_true g10
  have g11 := of_decide_eq_true g11
  have hr11 : reg st.data .r11 = BitVec.ofNat 64 I := A.str
  refine walk_thenAcc hk wAo (wfZ st.data) ⟨trivial, trivial⟩ (fun r b m hb => ?_) (fun r b m hb => ?_) hpc
    (matchZ st.data) ⟨?_, trivial⟩
  · simp [envZ, Env.ofMachine] at hb
  · simp [envZ, Env.ofMachine] at hb
  rintro s1 ⟨hm, -, hpc1⟩
  have hm : Match (envZ st.data) wAo.S0 s1.data := hm
  have keep : ∀ r, [Reg64.r9, .rdi, .r10, .r11, .r12].contains r = false → reg s1.data r = reg st.data r := fun r hr =>
    hm.regs r _ (keepsRegs_get gk hr)
  have h10 : reg s1.data .r10 = base + BitVec.ofNat 64 (8 * (i * I)) := by
    refine (hm.regs .r10 _ g10).trans ?_
    show BinOp.apply .add .W64 (reg st.data .rdx) (BinOp.apply .mul .W64
      (BinOp.apply .mul .W64 (reg st.data .r8) (reg st.data .r11)) (BitVec.ofNat 64 8)) = _
    rw [A.rdx, A.r8, hr11, row_eval]
  have h15 : reg s1.data .r15 = pass := (keep .r15 rfl).trans A.r15
  have hL : LineAt d0 (lineDst base I J) s (8 * (i + 1)) (8 * i + 0) 0 (reg s1.data) s1.data :=
    ⟨fun _ _ => rfl, (hm.regs .r9 _ g9).trans A.rdi, hm.regs .r11 _ g11,
      (hm.regs .rdi _ gdi).trans (row_stop A.rsi A.rdi), hm.df.trans A.df,
      A.mem.congr fun q => ProverX64V3Clmul.Trace.get?_of_unwritten hm (wfZ _) gw fun r hr =>
        absurd hr List.not_mem_nil⟩
  refine (lines_run hk wAi_run wAi_ok L hal (a := 8 * i) (e := 8 * (i + 1)) (by omega) h15 (fun q hq => by
    rw [h10]
    exact lineDst_row base I J i (by omega)) 7 0 s1 (by omega) hpc1 hL).bindR fun s2 ⟨hpc2, L2⟩ => ?_
  have k2 : ∀ r, [Reg64.rbx, .r9, .r11, .r14].contains r = false → reg s2.data r = reg s1.data r := L2.regs
  refine (row_end hk wAe_run wAe_ok.1 hi (by omega) hpc2 ((k2 .rcx rfl).trans ((keep .rcx rfl).trans A.rcx))
    ((k2 .rax rfl).trans ((keep .rax rfl).trans A.rax)) ((k2 .r8 rfl).trans ((keep .r8 rfl).trans A.r8))).monoR
    fun s3 ⟨hm3, hd3, hax, h8, hn, ho⟩ => ⟨?_, hn, ho⟩
  have hm3 : Match (envZ s2.data) wAe.S0 s3.data := hm3
  have k3 : ∀ r, [Reg64.rax, .r8, .r11].contains r = false → reg s3.data r = reg s2.data r := fun r hr =>
    hm3.regs r _ (keepsRegs_get wAe_ok.2.2 hr)
  exact ⟨(k3 .rsp rfl).trans ((k2 .rsp rfl).trans ((keep .rsp rfl).trans A.rsp)),
    (k3 .r15 rfl).trans ((k2 .r15 rfl).trans h15),
    (k3 .rcx rfl).trans ((k2 .rcx rfl).trans ((keep .rcx rfl).trans A.rcx)),
    (k3 .rsi rfl).trans ((k2 .rsi rfl).trans ((keep .rsi rfl).trans A.rsi)),
    (k3 .rdx rfl).trans ((k2 .rdx rfl).trans ((keep .rdx rfl).trans A.rdx)),
    (k3 .rdi rfl).trans ((k2 .rdi rfl).trans L2.stop), h8, hax, hm3.df.trans L2.df,
    (hm3.regs .r11 _ wAe_ok.2.1).trans ((k2 .r12 rfl).trans ((hm.regs .r12 _ g12).trans hr11)), L2.mem.congr hd3⟩

/-- **A row of `B`**, the copy from the stage: the stride in the frame at 24. The frame starts at `b`. -/
theorem rowB (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) {R I i : Nat} {b : BitVec 64}
    (L : Lines d0 (lineDst base I J) s pass (8 * R) J (InRange b 520) Rd Wr)
    (hal : ∀ c < 8 * R, (lineDst base I J c).toNat % 32 = 0) (hbn : NoWrap b 520)
    (hbm : Mapped d0 b 520) (hI : WordAt d0 (b + BitVec.ofNat 64 24) 8 I) (hi : i < R) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 1365))
    (A : RowAt d0 (lineDst base I J) s pass base (b + 8#64) R i (fun _ => True) st.data) :
    Eventually (step1Acc Rd Wr Host.exe) (fun s' =>
      RowAt d0 (lineDst base I J) s pass base (b + 8#64) R (i + 1) (fun _ => True) s'.data ∧
        (i + 1 < R → s'.pc = Host.addrOf (k + 1365)) ∧ (¬ i + 1 < R → s'.pc = Host.addrOf (k + 976))) st := by
  have hsn : s.toNat + 64 * (8 * R) ≤ 2 ^ 64 := L.snw
  obtain ⟨go, gsp, gk⟩ := wBo_ok
  simp only [rowOk, Bool.and_eq_true] at go
  obtain ⟨⟨⟨⟨g9, gdi⟩, g10⟩, g11⟩, gw⟩ := go
  have g9 := of_decide_eq_true g9
  have gdi := of_decide_eq_true gdi
  have g10 := of_decide_eq_true g10
  have g11 := of_decide_eq_true g11
  have hwf : (envR b st.data).WFRo := by
    refine Env.wf_of_ro ⟨⟨fun j hj => A.mem.kept _ (hbm j hj), hbn⟩, trivial⟩ fun r r' x x' m m' hr hne h1 _ => ?_
    have h3 : r < 1 := (List.getElem?_eq_some_iff.mp h1).1
    obtain rfl : r = 0 := by omega
    exact absurd List.mem_cons_self hr
  have hld : (envR b st.data).load 0 24 8 = BitVec.ofNat 64 I :=
    ProverX64V3Clmul.Trace.eval_load (hI.of_agree fun j hj => A.mem.off L (by omega) (.inr (.inr (by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact ProverAsm.Runtime.inRange_ofLt (by omega)))))
  have hm0 : Match (envR b st.data) sRowB st.data :=
    match_ofMachine_ro ⟨rfl, trivial⟩ ⟨A.rsp, trivial⟩ trivial trivial trivial
  refine walk_thenAcc hk wBo hwf ⟨trivial, trivial⟩ (fun r x m hb j hj => ?_) (fun r x m hb hr j hj => ?_) hpc hm0
    ⟨?_, trivial⟩
  · rcases r with _ | r
    · cases hb
      exact L.read _ (.inr (.inr (ProverAsm.Runtime.inRange_ofLt hj)))
    · simp [envR, Env.ofMachine] at hb
  · rcases r with _ | r
    · exact absurd List.mem_cons_self hr
    · simp [envR, Env.ofMachine] at hb
  rintro s1 ⟨hm, -, hpc1⟩
  have hm : Match (envR b st.data) wBo.S0 s1.data := hm
  have keep : ∀ r, [Reg64.r9, .rdi, .r10, .r11, .rsp].contains r = false → reg s1.data r = reg st.data r := fun r hr =>
    hm.regs r _ (keepsRegs_get gk hr)
  have hsp1 : reg s1.data .rsp = b + 8#64 := hm.regs .rsp _ gsp
  have h10 : reg s1.data .r10 = base + BitVec.ofNat 64 (8 * (i * I)) := by
    refine (hm.regs .r10 _ g10).trans ?_
    show BinOp.apply .add .W64 (reg st.data .rdx) (BinOp.apply .mul .W64
      (BinOp.apply .mul .W64 (reg st.data .r8) ((envR b st.data).load 0 24 8)) (BitVec.ofNat 64 8)) = _
    rw [A.rdx, A.r8, hld, row_eval]
  have h15 : reg s1.data .r15 = pass := (keep .r15 rfl).trans A.r15
  have hL : LineAt d0 (lineDst base I J) s (8 * (i + 1)) (8 * i + 0) 0 (reg s1.data) s1.data :=
    ⟨fun _ _ => rfl, (hm.regs .r9 _ g9).trans A.rdi, hm.regs .r11 _ g11,
      (hm.regs .rdi _ gdi).trans (row_stop A.rsi A.rdi), hm.df.trans A.df,
      A.mem.congr fun q => ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf gw fun r hr => absurd hr List.not_mem_nil⟩
  refine (lines_run hk wBi_run wBi_ok L hal (a := 8 * i) (e := 8 * (i + 1)) (by omega) h15 (fun q hq => by
    rw [h10]
    exact lineDst_row base I J i (by omega)) 7 0 s1 (by omega) hpc1 hL).bindR fun s2 ⟨hpc2, L2⟩ => ?_
  have k2 : ∀ r, [Reg64.rbx, .r9, .r11, .r14].contains r = false → reg s2.data r = reg s1.data r := L2.regs
  refine (row_end hk wBe_run wBe_ok.1 hi (by omega) hpc2 ((k2 .rcx rfl).trans ((keep .rcx rfl).trans A.rcx))
    ((k2 .rax rfl).trans ((keep .rax rfl).trans A.rax)) ((k2 .r8 rfl).trans ((keep .r8 rfl).trans A.r8))).monoR
    fun s3 ⟨hm3, hd3, hax, h8, hn, ho⟩ => ⟨?_, hn, ho⟩
  have hm3 : Match (envZ s2.data) wBe.S0 s3.data := hm3
  have k3 : ∀ r, [Reg64.rax, .r8].contains r = false → reg s3.data r = reg s2.data r := fun r hr =>
    hm3.regs r _ (keepsRegs_get wBe_ok.2 hr)
  exact ⟨(k3 .rsp rfl).trans ((k2 .rsp rfl).trans hsp1), (k3 .r15 rfl).trans ((k2 .r15 rfl).trans h15),
    (k3 .rcx rfl).trans ((k2 .rcx rfl).trans ((keep .rcx rfl).trans A.rcx)),
    (k3 .rsi rfl).trans ((k2 .rsi rfl).trans ((keep .rsi rfl).trans A.rsi)),
    (k3 .rdx rfl).trans ((k2 .rdx rfl).trans ((keep .rdx rfl).trans A.rdx)),
    (k3 .rdi rfl).trans ((k2 .rdi rfl).trans L2.stop), h8, hax, hm3.df.trans L2.df, trivial, L2.mem.congr hd3⟩

/-- **All the rows**, from a contract of one row. -/
theorem rows_run {head R : Nat} {str : MachineData → Prop} (row : ∀ i < R, ∀ st : MachineState,
      st.pc = Host.addrOf (k + head) → RowAt d0 dst s pass base sp R i str st.data →
      Eventually (step1Acc Rd Wr Host.exe) (fun s' => RowAt d0 dst s pass base sp R (i + 1) str s'.data ∧
        (i + 1 < R → s'.pc = Host.addrOf (k + head)) ∧ (¬ i + 1 < R → s'.pc = Host.addrOf (k + 976))) st) :
    ∀ (r i : Nat) (st : MachineState), i + (r + 1) = R → st.pc = Host.addrOf (k + head) →
      RowAt d0 dst s pass base sp R i str st.data →
      Eventually (step1Acc Rd Wr Host.exe) (Streamed k d0 dst s pass sp R) st
  | 0, i, st, hr, hpc, A => (row i (by omega) st hpc A).monoR fun s' ⟨A', _, h⟩ =>
      ⟨h (by omega), A'.rsp, A'.r15, A'.df, by
        have hm := A'.mem
        rwa [show i + 1 = R by omega] at hm⟩
  | r + 1, i, st, hr, hpc, A => (row i (by omega) st hpc A).bindR fun s' ⟨A', h, _⟩ =>
      rows_run row r (i + 1) s' (by omega) (h (by omega)) A'

/-- **The streamed copy from the scratch.** -/
theorem streamA (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) {R I : Nat} (hR : 0 < R)
    {st : MachineState} (L : Lines d0 (lineDst base I J) s pass (8 * R) J Off Rd Wr)
    (hal : ∀ c < 8 * R, (lineDst base I J c).toNat % 32 = 0)
    (hpc : st.pc = Host.addrOf (k + 1319)) (A : RowAt d0 (lineDst base I J) s pass base sp R 0
      (fun m => reg m .r11 = BitVec.ofNat 64 I) st.data) :
    Eventually (step1Acc Rd Wr Host.exe) (Streamed k d0 (lineDst base I J) s pass sp R) st :=
  rows_run (head := 1319) (fun _ hi _ h A => rowA hk L hal hi h A) (R - 1) 0 st (by omega) hpc A

/-- **The streamed copy from the stage.** -/
theorem streamB (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) {R I : Nat} (hR : 0 < R)
    {b : BitVec 64} {st : MachineState}
    (L : Lines d0 (lineDst base I J) s pass (8 * R) J (InRange b 520) Rd Wr)
    (hal : ∀ c < 8 * R, (lineDst base I J c).toNat % 32 = 0) (hbn : NoWrap b 520)
    (hbm : Mapped d0 b 520) (hI : WordAt d0 (b + BitVec.ofNat 64 24) 8 I)
    (hpc : st.pc = Host.addrOf (k + 1365)) (A : RowAt d0 (lineDst base I J) s pass base (b + 8#64) R 0
      (fun _ => True) st.data) :
    Eventually (step1Acc Rd Wr Host.exe) (Streamed k d0 (lineDst base I J) s pass (b + 8#64) R) st :=
  rows_run (head := 1365) (fun _ hi _ h A => rowB hk L hal hbn hbm hI hi h A) (R - 1) 0 st (by omega) hpc A

end

end

#guard_axioms streamA
#guard_axioms streamB

end ProverX64V3Clmul.Ntt.GatheredRun
