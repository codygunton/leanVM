module

public import ProverAsm.Bus.X64.Table.Jobs.ExpFrame
public import ProverAsm.Runtime.ClaimAlloc
public import ProverAsm.Bus.X64.Table.Jobs.Expand
public import ProverAsm.Runtime.X64.ClaimEnds
import ProverAsm.Heavy

/-!
# The job of `table_sumcheck::expand`: from the thread's number to the first task

`find_slotX` finds the worker's slot. A worker's first claim sizes its scratch (`size_step`, to the call of `posix_memalign`), fills the new block, and stores it in the slot with cleared
accumulators (`fill_step`); `fail_step` is the end where the allocation failed. `load_step` comes to the first task. `PSt.toC` is the check of a stretch that ends at a call.
-/

namespace ProverAsm.Bus.X64.Table.Exp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.FieldE ProverAsm.Runtime
open ProverAsm.Statement.Commit (off)
open ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.KeccakGkr.FoldGroup (MemsetR)
open ProverAsm.Bus.X64.Table.Fold
open ProverAsm.Bus.X64.Table.Ent (offs)
open ProverX64V3Clmul.Bus

@[expose] public section

/-- **The check of a stretch from `i` to the call of `lb` whose return is at `j`.** -/
def goesC (p : Ph) (cs : List Nat) (i : Nat) (lb : Label) (j : Nat) (ch : List Reg64) (regs : List (Reg64 × Sym)) (mem : List (Loc × Sym)) (bad : List (SBool × Bool)) : Bool :=
  stFree none (p.S []) && match run Closure6Closure0Closure1.code (jumpTable Closure6Closure0Closure1.code) cs i (p.S []) with
  | some lv => lv.all fun lf ↦ (match lf.stop with | .at _ => true | .call _ j' => decide (j' = j) | _ => false) && (lf.conds.any (fun c ↦ bad.any fun c' ↦ decide (c = c')) ||
      (decide (lf.stop = .call lb j) && writesWithin lf.S p.lim && sameRegs (p.S []) lf.S ch && regs.all (fun q ↦ decide (lf.S.reg q.1 = some q.2)) && mem.all (fun q ↦ decide (symAt lf.S q.1 = some q.2))))
  | none => false

/-- The job's words on the way to the slot. -/
structure Fx where
  data : BitVec 64
  view : BitVec 64
  run : BitVec 64
  isc : BitVec 64
  zeroA : BitVec 64
  nA : BitVec 64
  mrc : BitVec 64
  slots : BitVec 64
  num : BitVec 64
  sl : BitVec 64
  T : Nat
  wk : Nat
  n : Nat

/-- What the front finds in memory. -/
structure FxMem [Kraken.Labels] (x : Cx) (f : Fx) : Prop where
  oD : Obj x f.data 16
  oV : Obj x f.view 24
  oR : Obj x f.run 8
  oR' : Obj x (off f.run 16) 8
  oI : Obj x f.isc 16
  oZ : Obj x f.zeroA 64
  oN : Obj x f.nA 8
  oW : Obj x f.num 8
  oG : Obj x (gotAddr "memset") 8
  oP : Obj x (gotAddr "posix_memalign") 8
  oS : WObj x f.sl 1184
  d0 : WAt x.m0.dmem f.data 0 f.view
  d8 : WAt x.m0.dmem f.data 8 f.run
  v0 : WAt x.m0.dmem f.view 0 f.slots
  v8 : WAt x.m0.dmem f.view 8 (BitVec.ofNat 64 1)
  v16 : WAt x.m0.dmem f.view 16 (BitVec.ofNat 64 f.T)
  r0 : WAt x.m0.dmem f.run 0 f.isc
  r16 : WAt x.m0.dmem (off f.run 16) 0 f.mrc
  i0 : WAt x.m0.dmem f.isc 0 f.zeroA
  i8 : WAt x.m0.dmem f.isc 8 f.nA
  n0 : WAt x.m0.dmem f.nA 0 (BitVec.ofNat 64 f.n)
  w0 : WAt x.m0.dmem f.num 0 (BitVec.ofNat 64 f.wk)
  g0 : WAt x.m0.dmem (gotAddr "memset") 0 (Kraken.label! "memset").toBitVec
  p0 : WAt x.m0.dmem (gotAddr "posix_memalign") 0 (Kraken.label! "posix_memalign").toBitVec
  wkLt : f.wk < f.T
  tLt : f.T < 2 ^ 64
  sl : f.sl = off f.slots (1280 * f.wk)
  aS : f.sl.toNat % 32 = 0
  aZ : f.zeroA.toNat % 32 = 0
  nPos : 0 < f.n
  nLt : f.n < 2 ^ 52

/-! ## The checks -/

def numS : Sym := .bin .mul .W64 (.load 4 0 8) (.load 2 8 8)
def slxS : Sym := .bin .shl .W64 (.bin .add .W64 numS (.bin .mul .W64 numS (.lit 4))) (.lit 8)
def slX : Sym := .bin .add .W64 (.load 2 0 8) slxS

/-- The environment, the view of the slots, the closure's word, the thread's number and the slot. -/
def xs : Ph where
  sizes := [1920, 16, 24, 8, 8, 1184]
  ro := [1, 2, 3, 4]
  regs := [(.rsp, .ptr 0 32), (.rbx, .ptr 1 0), (.r14, .ptr 2 0)]
  aliases := [(.load 1 8 8, 3, -16), (.bin .add .W64 (.reg .rax) (.label workerIdDtpoffLabel), 4, 0), (slX, 5, 0)]
  lim := [(0, 72, 80)]
def noneB : SBool := .cmp .eq .W64 (.load 5 0 8) (.lit 18446744073709551615)
def goB : SBool := .cmp .ult .W64 (.reg .r15) (.reg .r12)
def slotCh : List Reg64 := [.rax, .rcx, .rdx, .rsi, .r13]
def slotX (j : Nat) (b : Bool) : Bool := goesX Closure6Closure0Closure1.code xs [] [] [] [36, 1250, 1357, 1454] 16 j slotCh [(.r13, .load 3 0 8), (.rcx, .load 1 8 8)] [(.mem 0 72, slX)] [] [] [(zeroB Fold.leftS, true), (noneB, b), (.not goB, true)]

/-- The slot. -/
def xl : Ph where
  sizes := [1920, 1184]
  ro := []
  regs := [(.rsp, .ptr 0 32)]
  aliases := [(.load 0 72 8, 1, 0)]
  lim := [(0, 176, 192), (0, 712, 744)]
def loadX : Bool := goesX Closure6Closure0Closure1.code xl [] [] [] [49] 36 49 [.rax, .rcx, .rdi] [(.rdi, .load 1 16 8)]
  [(.mem 0 184, .load 1 16 8), (.mem 0 712, .reg .r13), (.mem 0 720, .reg .r12), (.mem 0 728, .bin .add .W64 (.load 1 8 8) (.lit 32)), (.mem 0 736, .load 1 8 8), (.mem 0 176, .bin .shl .W64 (.reg .r15) (.lit 7))] [] [] []

/-- The closure's words, the filling value, `n`, and the allocator's address. -/
def xa : Ph where
  sizes := [1920, 8, 16, 64, 8, 8]
  ro := [1, 2, 3, 4, 5]
  labels := [(gotLabel "posix_memalign", 5)]
  words := [⟨5, 0, 8, .label "posix_memalign"⟩]
  regs := [(.rsp, .ptr 0 32), (.rcx, .ptr 1 0)]
  bounds := [alignFact 0 32, alignFact 3 32]
  aliases := [(.load 1 0 8, 2, 0), (.load 2 0 8, 3, 0), (.load 2 8 8, 4, 0)]
  lim := [(0, 24, 32), (0, 216, 224), (0, 928, 992)]
def s5 : Sym := .bin .shl .W64 (.load 4 0 8) (.lit 5)
def s11 : Sym := .bin .shl .W64 (.load 4 0 8) (.lit 11)
def s58 : Sym := .bin .shr .W64 s5 (.lit 58)
def capA : Sym := .bin .merge .W8 s58 (.ite (.cmp .eq .W64 s58 (.lit 0)) (.lit 1) (.lit 0))
def capB : Sym := .bin .merge .W8 (.lit 9223372036854775777) (.ite (.cmp .ult .W64 s11 (.lit 9223372036854775777)) (.lit 1) (.lit 0))
def capC : SBool := .not (.cmp .eq .W8 (.bin .and .W8 capA capB) (.lit 0))
def allocCh : List Reg64 := [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rsp, .r14]
def allocOk : Bool := goesC xa [1270, 1292] 1250 "posix_memalign" 1281 allocCh [(.rsp, .ptr 0 24), (.rdi, .ptr 0 216), (.rsi, .lit 32), (.rdx, s11), (.r14, s5)] [] [(zeroB s11, true), (capC, false)]

def eaxB : SBool := .not (.cmp .eq .W32 (.bin .and .W32 (.reg .rax) (.reg .rax)) (.lit 0))
def xr : Ph := { cx with lim := [(0, 24, 32)] }
def failOk : Bool := goesC xr [1302] 1281 rawVecHandleErrorLabel 1463 [.rax, .rcx, .rsi, .rdi, .rsp] [(.rdi, .lit 32)] [] [(eaxB, false)]
def gotX : Bool := goesX Closure6Closure0Closure1.code cx [] [] [] [1302, 1459] 1281 1302 [.rax, .rcx] [(.rax, .load 0 216 8), (.rcx, .reg .r14)] [] [] [] [(eaxB, true), (zeroB (.load 0 216 8), true)]
def begX : Bool := goesX Closure6Closure0Closure1.code cx [] [] [] [1308, 1345] 1302 1308 [.rdx, .rsi] [(.rdx, .reg .rax), (.rsi, .bin .add .W64 (.reg .r14) (.lit 18446744073709551612))] [] [] [] [(zeroB (.reg .r14), true)]

/-- Four vectors of the new block. -/
def xf4 : Ph where
  sizes := [1920, 256]
  ro := []
  regs := [(.rsp, .ptr 0 32), (.rdx, .ptr 1 0)]
  bounds := [alignFact 0 32, alignFact 1 32]
  lim := [(1, 0, 256)]
def m4S : Sym := .bin .add .W64 (.lit 18446744073709551612) (.reg .rsi)
def filX (j : Nat) (b : Bool) : Bool := goesX Closure6Closure0Closure1.code xf4 [] [] [] [1308, 1328] 1308 j [.rdx, .rsi] [(.rdx, .ptr 1 256), (.rsi, m4S)] [] [] [] [(.not (.cmp .eq .W64 m4S (.lit 0)), b)]

/-- The last four vectors, the slot, and `memset`'s address. -/
def xe : Ph where
  sizes := [1920, 256, 1184, 8]
  ro := [3]
  labels := [(gotLabel "memset", 3)]
  words := [⟨3, 0, 8, .label "memset"⟩]
  regs := [(.rsp, .ptr 0 32), (.rdx, .ptr 1 0)]
  bounds := [alignFact 0 32, alignFact 1 32]
  aliases := [(.load 0 72 8, 2, 0)]
  lim := [(0, 24, 32), (1, 0, 256), (2, 0, 24)]
def storeOk : Bool := goesC xe [] 1328 "memset" 1355 [.rdi, .rdx, .rsi, .rsp] [(.rsp, .ptr 0 24), (.rdi, .bin .add .W64 (.load 0 72 8) (.lit 32)), (.rdx, .lit 1152), (.rsi, .lit 0)]
  [(.mem 2 0, .reg .rcx), (.mem 2 8, .reg .rax), (.mem 2 16, .reg .r14)] []
def goX : Bool := goesX Closure6Closure0Closure1.code cx [] [] [] [36, 1357] 1355 36 [] [] [] [] [] [(goB, false)]

end

public section

theorem frontX_ok : (slotX 36 true && slotX 1250 false && loadX && allocOk && failOk && gotX && begX && filX 1308 false && filX 1328 true && storeOk && goX) = true := by decide +kernel

variable [Host] {x : Cx} {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop} {st : MachineState} {f : Fx}

/-- A load of a word that memory holds. -/
theorem own_load {p : Ph} {bs : List (BitVec 64 × Nat)} {d : MachineData} (hwf : (p.env bs d).WFRo) {r n o : Nat} {a v : BitVec 64} (hb : bs[r]? = some (a, n)) (hv : WAt d.dmem a o v) (hle : o + 8 ≤ n) :
    (Sym.load r o 8).eval (p.env bs d) = v := by
  have := at_of_wAt hwf hb (o := 0) (WAt.off.2 (by rw [Nat.zero_add]; exact hv)) (by omega)
  rwa [Nat.zero_add] at this

/-- The environment of a stretch that ends at a call. -/
@[expose] def retEnv (p : Ph) (bs : List (BitVec 64 × Nat)) (d : MachineData) (r : Int64) : Env := { p.env bs d with ret := r.toBitVec }

/-- **A stretch to a call.** -/
theorem PSt.toC (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hpl : Placed Closure6Closure0Closure1.code k) {p : Ph} {bs : List (BitVec 64 × Nat)} (hr : Rgs x p bs) (h : Good x) {i : Nat}
    (s : PSt p bs k i st.data [] (fun _ ↦ 0) [] st) {cs : List Nat} {lb : Label} {j : Nat} {ch : List Reg64} {regs : List (Reg64 × Sym)} {mem : List (Loc × Sym)} {bad : List (SBool × Bool)} (hc : goesC p cs i lb j ch regs mem bad = true)
    (hbad : ∀ q ∈ bad, q.1.eval (retEnv p bs st.data (Host.addrOf (k + j))) ≠ q.2) {L : List (Nat × Nat)} (hl : ∀ q ∈ p.lim, q.1 = 0 → q.2 ∈ L)
    {W : BitVec 64 → Prop} (hW : ∀ q ∈ p.lim, 0 < q.1 → ∀ a n, bs[q.1]? = some (a, n) → ∀ u, a.toNat + q.2.1 ≤ u.toNat → u.toNat < a.toNat + q.2.2 → W u) {R : MachineState → Prop}
    (cont : ∀ st', Did x (Kraken.label! lb) ch L W st st' → retOf st'.data = Host.addrOf (k + j) → (∀ q ∈ regs, reg st'.data q.1 = q.2.eval (retEnv p bs st.data (Host.addrOf (k + j)))) →
      (∀ q ∈ mem, p.at bs st'.data q.1 = q.2.eval (retEnv p bs st.data (Host.addrOf (k + j)))) → Eventually tr R st') : Eventually tr R st := by
  unfold goesC at hc
  rw [Bool.and_eq_true] at hc
  obtain ⟨hf, hc⟩ := hc
  split at hc
  · rename_i lv hw
    rw [List.all_eq_true] at hc
    let env := retEnv p bs st.data (Host.addrOf (k + j))
    have hm0 : Match env (p.S []) st.data := Match.ret s.m hf
    have wf : env.WFRo := ⟨s.wf.noWrap, s.wf.mapped, s.wf.disjointOf⟩
    have hin := hr.inB h
    refine walk_thenR (env := env) (fun s P h ↦ .single (hlift s P h)) hpl hw wf (allOf_of_forall fun lf hlf ↦ ?_) (fun r a n hb j hj ↦ (hin r a n hb j hj).1) (fun r a n hb hr j hj ↦ (hin r a n hb j hj).2 hr) s.pc hm0 (allOf_of_forall fun lf hlf st' ⟨hm, hcs, hpc⟩ ↦ ?_)
    · have := hc lf hlf
      rw [Bool.and_eq_true] at this
      have h1 := this.1
      cases hs : lf.stop <;> rw [hs] at h1 <;> first | trivial | (obtain rfl := of_decide_eq_true h1; rfl)
    · have := hc lf hlf
      simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at this
      rcases this.2 with ⟨c, h1, c', h2, rfl⟩ | ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
      · exact absurd (mem_of_allOf hcs h1) (hbad c h2)
      · rw [h1] at hpc
        rw [List.all_eq_true] at h4 h5
        have kp := hm.kept_ro wf
        refine cont st' ⟨hpc.1, fun r hn ↦ ?_, hm.df, kp, (hm.sameOutside_within wf h2).mono fun a ⟨q, hq, c, n, hb, h6, h7⟩ ↦ ?_⟩ hpc.2 (fun q hq ↦ hm.regs _ _ (of_decide_eq_true (h4 q hq))) fun q hq ↦ ?_
        · have h6 := List.all_eq_true.mp h3 r (by cases r <;> simp [allRegs])
          rcases Bool.or_eq_true _ _ ▸ h6 with h6 | h6
          · obtain ⟨q, hq, he⟩ := List.any_eq_true.1 h6
            exact absurd (Reg64.eq_of_beq he ▸ hq) hn
          · split at h6
            · rename_i v v' h7 h8
              rw [hm.regs r _ h8, hm0.regs r _ h7, of_decide_eq_true h6]
            · cases h6
        · have hb : bs[q.1]? = some (c, n) := hb
          rcases Nat.eq_zero_or_pos q.1 with h0 | h0
          · rw [h0, hr.fr] at hb
            cases hb
            have h8 := h.room; have h9 := h.rsp
            have e : (rspOf x.m0 - BitVec.ofNat 64 x.fsz).toNat = (rspOf x.m0).toNat - x.fsz := ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by omega)
            exact .inr ⟨q.2, hl q hq h0, by omega, by omega⟩
          · exact .inl (hW q hq h0 c n hb a h6 h7)
        · have h6 := of_decide_eq_true (h5 q hq)
          have wf' : (p.env bs st'.data).WFRo := ⟨wf.noWrap, fun r a n hb j hj ↦ kp _ (wf.mapped r a n hb j hj), wf.disjointOf⟩
          obtain ⟨l, t⟩ := q
          cases l with
          | vr r j =>
            simp only [symAt] at h6
            split at h6
            · obtain ⟨ls, h7, rfl⟩ := Option.map_eq_some_iff.mp h6
              exact hm.vregs r ls h7 j (by simp only [AvxWidth.bits]; omega)
            · cases h6
          | mem r o =>
            have h7 := h6
            simp only [symAt] at h7
            split at h7
            · rename_i n hn
              split at h7
              · rename_i hle
                obtain ⟨a, ha⟩ := hm.regions r n hn
                exact (Ph.at_mem wf' ha hle).trans (word_match wf hm ha h6)
              · cases h7
            · cases h7
  · cases hc

/-- **The worker's slot.** -/
theorem find_slotX (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hpl : Placed Closure6Closure0Closure1.code k) (H : FxMem x f) (A : AtX x k 16 st) (hax : reg st.data .rax + addrOf workerIdDtpoffLabel = f.num) (hbx : reg st.data .rbx = f.data)
    (h14 : reg st.data .r14 = f.view) (hR : ∀ a, x.R a → st.data.dmem.get? a = x.m0.dmem.get? a) {start stop : Nat} (hlt : start < stop) (h64 : stop < 2 ^ 64) (h12 : reg st.data .r12 = BitVec.ofNat 64 stop) (h15 : reg st.data .r15 = BitVec.ofNat 64 start) {w : BitVec 64}
    (tg : WAt st.data.dmem f.sl 0 w) {R : MachineState → Prop}
    (cont : ∀ st', Did x (Host.addrOf (k + if w = 18446744073709551615#64 then 1250 else 36)) slotCh [(72, 80)] (fun _ ↦ False) st st' → reg st'.data .r13 = f.mrc → reg st'.data .rcx = f.run → FV x st'.data 40 f.sl → Eventually tr R st') : Eventually tr R st := by
  have hg := A.good
  let rest : List (BitVec 64 × Nat) := [(f.data, 16), (f.view, 24), (off f.run 16, 8), (f.num, 8), (f.sl, 1184)]
  have hr : Rgs x xs (fr x rest) := by
    refine A.rgs (by decide) (fun r a n hb ↦ ?_) fun r hr r' hr' h h' ↦ ?_
    · have hi : r < 5 := (List.getElem?_eq_some_iff.1 hb).1
      interval_cases r <;> cases hb
      exacts [⟨fun _ ↦ H.oD, fun h ↦ absurd (by decide) h⟩, ⟨fun _ ↦ H.oV, fun h ↦ absurd (by decide) h⟩, ⟨fun _ ↦ H.oR', fun h ↦ absurd (by decide) h⟩, ⟨fun _ ↦ H.oW, fun h ↦ absurd (by decide) h⟩, ⟨fun h ↦ absurd h (by decide), fun _ ↦ H.oS⟩]
    · have : ∀ r < 5, r + 1 ∉ xs.ro → r = 4 := by decide
      exact (this r hr h).trans (this r' hr' h').symm
  have hwf := hr.wf hg A.kept
  let env := xs.env (fr x rest) st.data
  have wl := H.wkLt; have tl := H.tLt
  have d8 : (Sym.load 1 8 8).eval env = f.run := rd_load hwf (r := 1) (n := 16) rfl H.oD hR H.d8 (by decide)
  have v0 : (Sym.load 2 0 8).eval env = f.slots := rd_load hwf (r := 2) (n := 24) rfl H.oV hR H.v0 (by decide)
  have v8 : (Sym.load 2 8 8).eval env = BitVec.ofNat 64 1 := rd_load hwf (r := 2) (n := 24) rfl H.oV hR H.v8 (by decide)
  have v16 : (Sym.load 2 16 8).eval env = BitVec.ofNat 64 f.T := rd_load hwf (r := 2) (n := 24) rfl H.oV hR H.v16 (by decide)
  have n0 : (Sym.load 4 0 8).eval env = BitVec.ofNat 64 f.wk := rd_load hwf (r := 4) (n := 8) rfl H.oW hR H.w0 (by decide)
  have r0 : (Sym.load 3 0 8).eval env = f.mrc := rd_load hwf (r := 3) (n := 8) rfl H.oR' hR H.r16 (by decide)
  have em := ev_mul n0 v8
  have esl : slX.eval env = f.sl := by
    have e1 : slxS.eval env = BitVec.ofNat 64 (1280 * f.wk) := (ev_shl (j := 8) (ev_add em (ev_mul em (ev_lit 4))) (by decide)).trans (congrArg (BitVec.ofNat 64) (by omega))
    refine (congrArg₂ (BinOp.apply .add .W64) v0 e1).trans ?_
    rw [H.sl]
    simp only [BinOp.apply, low_W64, ext_W64]
  have esub : Fold.subS.eval env = BitVec.ofNat 64 (f.T - f.wk) := (ev_sub v16 em (by omega)).trans (by rw [Nat.mul_one])
  have elft : Fold.leftS.eval env = BitVec.ofNat 64 1 := by
    rw [Fold.leftS, ev_ite, ev_not, eval_ult esub v8 (by omega) (by decide), show decide (f.T - f.wk < 1) = false from decide_eq_false (by omega)]
    exact v8
  have s0 := A.start (p := xs) hr ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ rfl rfl rfl (by
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨A.rsp.trans (rsp_x x), hbx.trans (BitVec.add_zero _).symm, h14.trans (BitVec.add_zero _).symm⟩) (by
    simp only [xs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨d8.trans ?_, ?_, esl.trans (BitVec.add_zero _).symm⟩
    · show f.run = f.run + 16#64 + BitVec.ofInt 64 (-16)
      rw [BitVec.add_assoc]
      exact (BitVec.add_zero _).symm
    · show BinOp.apply .add .W64 (reg st.data .rax) (addrOf workerIdDtpoffLabel) = f.num + 0#64
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hax, BitVec.add_zero])
  have ew : (Sym.load 5 0 8).eval env = w := own_load hwf (r := 5) (n := 1184) rfl tg (by decide)
  have en : noneB.eval env = decide (w = 18446744073709551615#64) := by
    simp only [noneB, SBool.eval, CmpOp.apply, low_W64]
    rw [ew]
    by_cases h0 : w = 18446744073709551615#64
    · rw [h0]; rfl
    · rw [decide_eq_false h0]; exact beq_eq_false_iff_ne.2 h0
  have el : goB.eval env = true := (eval_ult (show (Sym.reg .r15).eval env = _ from h15) (show (Sym.reg .r12).eval env = _ from h12) (by omega) h64).trans (decide_eq_true hlt)
  have ok := frontX_ok
  simp only [Bool.and_eq_true] at ok
  have ok : slotX (if w = 18446744073709551615#64 then 1250 else 36) (!decide (w = 18446744073709551615#64)) = true := by
    by_cases h0 : w = 18446744073709551615#64
    · simp only [h0, ite_true, decide_true]; exact ok.1.1.1.1.1.1.1.1.1.2
    · simp only [h0, ite_false, decide_false]; exact ok.1.1.1.1.1.1.1.1.1.1
  refine PSt.toX (vc := []) (L := [(72, 80)]) (W := fun _ ↦ False) hlift hpl hr hg s0 (by simp) ok ?_ (by simp [xs]) (by simp [xs]) fun s1 D1 r1 m1 _ _ ↦ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · rw [show SBool.eval _ _ = _ from ev_zero elft (by decide) (by decide)]; decide
    · rw [show SBool.eval _ _ = _ from en]; cases decide (w = 18446744073709551615#64) <;> decide
    · rw [ev_not, show goB.eval _ = _ from el]; decide
  · exact cont s1 D1 ((r1 (.r13, .load 3 0 8) (by simp)).trans r0) ((r1 (.rcx, .load 1 8 8) (by simp)).trans d8) (fv_of (A.next D1 (by simp [slotCh])) hr (by decide) ((m1 (.mem 0 72, slX) (by simp)).trans esl))

/-- **To the first task.** -/
theorem load_step (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hpl : Placed Closure6Closure0Closure1.code k) {T : Tx} (oS : WObj x T.sl 1184) (A : AtX x k 36 st) (df : st.data.df = false) {start stop : Nat} (hlt : start < stop)
    (h12 : reg st.data .r12 = BitVec.ofNat 64 stop) (h13 : reg st.data .r13 = T.h.mrc) (h15 : reg st.data .r15 = BitVec.ofNat 64 start) (f40 : FV x st.data 40 T.sl) (s8 : WAt st.data.dmem T.sl 8 T.p) (s16 : WAt st.data.dmem T.sl 16 (BitVec.ofNat 64 (32 * T.h.n)))
    {R : MachineState → Prop} (cont : ∀ st', Did x (Host.addrOf (k + 49)) [.rax, .rcx, .rdi] [(176, 192), (712, 744)] (fun _ ↦ False) st st' → TkSt x k T stop start st' → Eventually tr R st') : Eventually tr R st := by
  have hg := A.good
  have hz := A.fsz
  have hF : ∀ a : BitVec 64, False → x.O a := fun _ h ↦ h.elim
  let rest : List (BitVec 64 × Nat) := [(T.sl, 1184)]
  have hr : Rgs x xl (fr x rest) := by
    refine A.rgs (by decide) (fun r a n hb ↦ ?_) fun r hr r' hr' h h' ↦ ?_
    · have hi : r < 1 := (List.getElem?_eq_some_iff.1 hb).1
      interval_cases r
      cases hb
      exact ⟨fun h ↦ absurd h (by decide), fun _ ↦ oS⟩
    · have h1 : r < 1 := hr
      have h2 : r' < 1 := hr'
      omega
  have hwf := hr.wf hg A.kept
  let env := xl.env (fr x rest) st.data
  have l8 : (Sym.load 1 8 8).eval env = T.p := own_load hwf (r := 1) (n := 1184) rfl s8 (by decide)
  have l16 : (Sym.load 1 16 8).eval env = BitVec.ofNat 64 (32 * T.h.n) := own_load hwf (r := 1) (n := 1184) rfl s16 (by decide)
  have s0 := A.start (p := xl) hr ⟨rfl, rfl, trivial⟩ rfl rfl rfl (by
    simp only [xl, List.mem_singleton, forall_eq]
    exact A.rsp.trans (rsp_x x)) (by
    simp only [xl, List.mem_singleton, forall_eq]
    exact (fv_eval A hr (o := 40) f40 (by decide)).trans (BitVec.add_zero _).symm)
  have ok := frontX_ok
  simp only [Bool.and_eq_true] at ok
  refine PSt.toX (vc := []) (L := [(176, 192), (712, 744)]) (W := fun _ ↦ False) hlift hpl hr hg s0 (by simp) ok.1.1.1.1.1.1.1.1.2 (by simp) (by simp [xl]) (by simp [xl]) fun s1 D1 r1 m1 _ _ ↦ ?_
  have A1 := A.next D1 (by simp)
  have mv : ∀ {o : Nat} {s : Sym} {v : BitVec 64}, (Loc.mem 0 (32 + o), s) ∈ ([(.mem 0 184, .load 1 16 8), (.mem 0 712, .reg .r13), (.mem 0 720, .reg .r12), (.mem 0 728, .bin .add .W64 (.load 1 8 8) (.lit 32)), (.mem 0 736, .load 1 8 8),
      (.mem 0 176, .bin .shl .W64 (.reg .r15) (.lit 7))] : List (Loc × Sym)) → o ≤ 1880 → s.eval env = v → FV x s1.data o v := fun hm ho hv ↦ fv_of A1 (p := xl) (bs := fr x rest) hr ho ((m1 _ hm).trans hv)
  refine cont s1 D1 ⟨by rw [ite_eq_right (by omega)]; exact A1, D1.df.trans df, (D1.regs _ (by simp)).trans h13, (D1.regs _ (by simp)).trans h15, (r1 (.rdi, .load 1 16 8) (by simp)).trans l16, f40.did D1 hg hz hF (by decide), ?_,
    mv (o := 152) (s := .load 1 16 8) (by simp) (by decide) l16, mv (o := 680) (s := .reg .r13) (by simp) (by decide) h13, mv (o := 688) (s := .reg .r12) (by simp) (by decide) h12, ?_, mv (o := 704) (s := .load 1 8 8) (by simp) (by decide) l8⟩
  · exact mv (o := 144) (s := .bin .shl .W64 (.reg .r15) (.lit 7)) (by simp) (by decide) ((ev_shl (j := 7) (show (Sym.reg .r15).eval env = _ from h15) (by decide)).trans (congrArg (BitVec.ofNat 64) (by omega)))
  · refine mv (o := 696) (s := .bin .add .W64 (.load 1 8 8) (.lit 32)) (by simp) (by decide) ((congrArg (BinOp.apply .add .W64 · 32#64) l8).trans ?_)
    simp only [BinOp.apply, low_W64, ext_W64]

/-- **To the call of `posix_memalign`**, with the scratch's `2048 n` bytes. -/
theorem size_step (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hpl : Placed Closure6Closure0Closure1.code k) (H : FxMem x f) (A : AtX x k 1250 st) (hcx : reg st.data .rcx = f.run) (hR : ∀ a, x.R a → st.data.dmem.get? a = x.m0.dmem.get? a) {R : MachineState → Prop}
    (cont : ∀ st', Did x (Kraken.label! "posix_memalign") allocCh [(24, 32), (216, 224), (928, 992)] (fun _ ↦ False) st st' → retOf st'.data = Host.addrOf (k + 1281) → rspOf st'.data = rspOf x.m0 - 1888#64 → reg st'.data .rdi = rspOf x.m0 - 1912#64 + 216#64 →
      reg st'.data .rsi = 32#64 → reg st'.data .rdx = BitVec.ofNat 64 (2048 * f.n) → reg st'.data .r14 = BitVec.ofNat 64 (32 * f.n) → Eventually tr R st') : Eventually tr R st := by
  have hg := A.good
  let rest : List (BitVec 64 × Nat) := [(f.run, 8), (f.isc, 16), (f.zeroA, 64), (f.nA, 8), (gotAddr "posix_memalign", 8)]
  have hr : Rgs x xa (fr x rest) := by
    obtain ⟨a, b, c⟩ := ro_all (x := x) (p := xa) (rest := rest) rfl (by simp only [rest, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨H.oR, H.oI, H.oZ, H.oN, H.oP⟩)
    exact A.rgs a b c
  have hwf := hr.wf hg A.kept
  have l10 : (Sym.load 1 0 8).eval (xa.env (fr x rest) st.data) = f.isc := rd_load hwf (r := 1) (n := 8) rfl H.oR hR H.r0 (by decide)
  have l20 : (Sym.load 2 0 8).eval (xa.env (fr x rest) st.data) = f.zeroA := rd_load hwf (r := 2) (n := 16) rfl H.oI hR H.i0 (by decide)
  have l28 : (Sym.load 2 8 8).eval (xa.env (fr x rest) st.data) = f.nA := rd_load hwf (r := 2) (n := 16) rfl H.oI hR H.i8 (by decide)
  have l40 : (Sym.load 4 0 8).eval (xa.env (fr x rest) st.data) = BitVec.ofNat 64 f.n := rd_load hwf (r := 4) (n := 8) rfl H.oN hR H.n0 (by decide)
  have s0 : PSt xa (fr x rest) k 1250 st.data [] (fun _ ↦ 0) [] st := by
    refine hr.start hg A.kept A.pc ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ?_ ?_ ?_ ?_ ?_ (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm)
    · simp only [xa, List.mem_singleton, forall_eq]; rfl
    · simp only [xa, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨A.rsp.trans (rsp_x x), hcx.trans (BitVec.add_zero _).symm⟩
    · simp only [xa, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨A.al0, align32 rfl H.aZ⟩
    · simp only [xa, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨l10.trans (BitVec.add_zero _).symm, l20.trans (BitVec.add_zero _).symm, l28.trans (BitVec.add_zero _).symm⟩
    · simp only [xa, List.mem_singleton, forall_eq]
      intro i hi
      exact (hR _ (by have := H.oP.2.2 (0 + i) (by omega); exact this)).trans (H.p0 i hi)
  let env := retEnv xa (fr x rest) st.data (Host.addrOf (k + 1281))
  have np := H.nPos; have nl := H.nLt
  have e4 : (Sym.load 4 0 8).eval env = BitVec.ofNat 64 f.n := l40
  have e5 : s5.eval env = BitVec.ofNat 64 (32 * f.n) := (ev_shl (j := 5) e4 (by decide)).trans (congrArg (BitVec.ofNat 64) (by omega))
  have e11 : s11.eval env = BitVec.ofNat 64 (2048 * f.n) := (ev_shl (j := 11) e4 (by decide)).trans (congrArg (BitVec.ofNat 64) (by omega))
  have e58 : s58.eval env = BitVec.ofNat 64 0 := (ev_shr (j := 58) e5 (by omega) (by decide)).trans (congrArg (BitVec.ofNat 64) (Nat.div_eq_of_lt (by omega)))
  have eA : capA.eval env = BinOp.apply .merge .W8 0#64 1#64 := by
    refine congrArg₂ (BinOp.apply .merge .W8) e58 ?_
    rw [ev_ite, ev_eq e58 (ev_lit 0) (by decide) (by decide), ite_eq_left (by decide)]
    rfl
  have eB : capB.eval env = BinOp.apply .merge .W8 9223372036854775777#64 1#64 := by
    refine congrArg (BinOp.apply .merge .W8 9223372036854775777#64) ?_
    rw [ev_ite, eval_ult e11 (ev_lit 9223372036854775777) (by omega) (by decide), decide_eq_true (by omega), ite_eq_left rfl]
    rfl
  have eC : capC.eval env = true := by
    simp only [capC, SBool.eval, CmpOp.apply]
    rw [show (Sym.bin .and .W8 capA capB).eval env = BinOp.apply .and .W8 (capA.eval env) (capB.eval env) from rfl, eA, eB]
    exact (by decide : (!low .W8 (BinOp.apply .and .W8 (BinOp.apply .merge .W8 0#64 1#64) (BinOp.apply .merge .W8 9223372036854775777#64 1#64)) == low .W8 (BitVec.ofNat 64 0)) = true)
  have ok := frontX_ok
  simp only [Bool.and_eq_true] at ok
  refine PSt.toC (L := [(24, 32), (216, 224), (928, 992)]) (W := fun _ ↦ False) hlift hpl hr hg s0 ok.1.1.1.1.1.1.1.2 ?_ (by simp [xa]) (by simp [xa]) fun s1 D1 rt r1 _ ↦ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [show SBool.eval _ _ = _ from ev_zero e11 (by omega) (by omega)]; decide
    · rw [show SBool.eval _ _ = _ from eC]; decide
  · refine cont s1 D1 rt ((r1 (.rsp, .ptr 0 24) (by simp)).trans ?_) (r1 (.rdi, .ptr 0 216) (by simp)) (r1 (.rsi, .lit 32) (by simp)) ((r1 (.rdx, s11) (by simp)).trans e11) ((r1 (.r14, s5) (by simp)).trans e5)
    show rspOf x.m0 - 1912#64 + 24#64 = _
    bv_omega

theorem eax_eval {env : Env} : eaxB.eval env = !decide ((env.regs .rax).setWidth 32 = 0) := by
  simp only [eaxB, SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low, ext, Width.bits]
  congr 1
  generalize env.regs .rax = a
  by_cases h : a.setWidth 32 = 0
  · rw [decide_eq_true h]; simp [h]
  · rw [decide_eq_false h]
    refine beq_eq_false_iff_ne.2 fun h' ↦ h ?_
    simpa using h'

/-- **The allocation failed.** -/
theorem fail_step (hpl : Placed Closure6Closure0Closure1.code k) (A : AtX x k 1281 st) (h0 : (reg st.data .rax).setWidth 32 ≠ 0) (hR : Host.refuses) : Eventually (step1Acc x.Rd x.Wr Host.exe) (ClaimNull (Table.expandCalls k)) st := by
  have hr : Rgs x xr (fr x []) := A.rgs (by decide) (fun r a n h ↦ by cases h) fun r h ↦ by cases h
  have s0 := A.start (p := xr) hr ⟨rfl, trivial⟩ rfl rfl rfl (by
    simp only [xr, cx, List.mem_singleton, forall_eq]
    exact A.rsp.trans (rsp_x x)) (fun _ hm ↦ by cases hm)
  have ok := frontX_ok
  simp only [Bool.and_eq_true] at ok
  refine ClaimNull.of_run (s := ⟨"posix_memalign", Host.addrOf (k + 1281), fun a ↦ a.setWidth 32 ≠ 0, VecExit, fun _ _ ↦ True⟩) (by simp [Table.expandCalls]) A.pc h0 hR
    (PSt.toC (L := [(24, 32)]) (W := fun _ ↦ False) (fun _ _ h ↦ h) hpl hr A.good s0 ok.1.1.1.1.1.1.2 ?_ (by simp [xr]) (by simp [xr]) fun s1 D1 _ r1 _ ↦ .done _ ⟨D1.pc, ?_, hR⟩)
  · intro q hq
    simp only [List.mem_singleton] at hq
    subst hq
    rw [eax_eval]
    refine fun h ↦ h0 ?_
    have h : (!decide ((reg st.data .rax).setWidth 32 = 0)) = false := h
    simpa using h
  · rw [show reg s1.data .rdi = _ from r1 (.rdi, .lit 32) (by simp)]
    exact (by decide : 32#64 ≠ 0#64)

/-- **`memset`** of zeros to `n` of the code's own bytes, from its entry. -/
theorem memset_m {Sm : Nat} (hms : MemsetR tr x.Rd x.Wr Sm) (hg : Good x) (hz : x.fsz = 1912) (hS : Sm + 1888 ≤ x.S) {j n : Nat} {dst : BitVec 64} (oD : WObj x dst n) (hpc : st.pc = Kraken.label! "memset") (hrt : retOf st.data = Host.addrOf (k + j))
    (sp : rspOf st.data = rspOf x.m0 - 1888#64) (hdf : st.data.df = false) (hk : Kept x.m0.dmem st.data.dmem) (rdi : reg st.data .rdi = dst) (rdx : (reg st.data .rdx).toNat = n) (rsi : reg st.data .rsi = 0) {R : MachineState → Prop}
    (cont : ∀ st', Did x (Host.addrOf (k + j)) (.rsp :: callCh) [(0, 32)] (fun a ↦ InRange dst n a ∨ Low x a) st st' → rspOf st'.data = rspOf x.m0 - 1880#64 → (∀ i < n, st'.data.dmem.get? (dst + BitVec.ofNat 64 i) = some 0) → Eventually tr R st') : Eventually tr R st := by
  have hrs := hg.rsp; have hrm := hg.room
  have esp : (rspOf st.data).toNat = (rspOf x.m0).toNat - 1888 := by rw [sp]; exact ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by show 1888 ≤ _; omega)
  have nD := oD.1
  have sm1 : Sm ≤ (rspOf st.data).toNat := by omega
  have sc1 : ∀ {a : BitVec 64}, scratchRet st.data Sm a ↔ (rspOf x.m0).toNat - 1888 - Sm ≤ a.toNat ∧ a.toNat < (rspOf x.m0).toNat - 1880 := fun {a} ↦
    (ProverX64V3Clmul.KeccakGkr.scratchRet_iff sm1 (by omega)).trans (by omega)
  have sc : ∀ {a : BitVec 64}, scratch st.data Sm a ↔ (rspOf x.m0).toNat - 1888 - Sm ≤ a.toNat ∧ a.toNat < (rspOf x.m0).toNat - 1888 := fun {a} ↦
    (ProverX64V3Clmul.KeccakGkr.scratch_iff sm1).trans (by omega)
  have offStk : ∀ {a : BitVec 64}, InRange dst n a → ¬ ((rspOf x.m0).toNat - x.S ≤ a.toNat ∧ a.toNat < (rspOf x.m0).toNat + 8) := fun ha hn ↦ (hg.owns _ (obj_in oD ha)).2 ((hg.scrR _).2 hn)
  have up : ∀ q, scratchRet st.data Sm q → scratchRet x.m0 x.S q := fun q hq ↦ (hg.scrR q).2 (by have := sc1.1 hq; omega)
  have inN : ∀ {a : BitVec 64}, InRange dst n a ↔ dst.toNat ≤ a.toNat ∧ a.toNat < dst.toNat + n := fun {a} ↦ Sym.inRange_iff nD
  have hstk1 : ∀ S' ≤ Sm, StackOk st.data S' := fun S' hS' ↦ by
    refine ⟨by omega, by omega, fun i hi ↦ hk _ (stk_some hg (up _ (sc1.2 ?_)))⟩
    have e1 : (rspOf st.data - BitVec.ofNat 64 S').toNat = (rspOf st.data).toNat - S' := ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by omega)
    rw [ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega), e1]
    omega
  have pre : MemsetPre st.data := by
    unfold MemsetPre
    simp only []
    rw [rdi, rdx]
    refine ⟨hstk1 0 (Nat.zero_le _), fun i hi ↦ hk _ (hg.owns _ (oD.2.2 i hi)).1, nD, ?_⟩
    unfold NoWrap at nD
    have p0 := oD.2.1
    unfold Apart
    by_contra hn
    rw [esp] at hn
    by_cases hc : dst.toNat ≤ (rspOf x.m0).toNat - 1888
    · have e : (dst + BitVec.ofNat 64 ((rspOf x.m0).toNat - 1888 - dst.toNat)).toNat = (rspOf x.m0).toNat - 1888 := by rw [ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)]; omega
      have := offStk (a := dst + BitVec.ofNat 64 ((rspOf x.m0).toNat - 1888 - dst.toNat)) (inN.2 (by rw [e]; omega))
      rw [e] at this
      omega
    · have := offStk (a := dst) (inN.2 (by omega))
      omega
  have hcall := hms st.data ⟨⟨pre, hstk1 Sm (Nat.le_refl _), ⟨by have := hg.al; omega, hdf⟩⟩, fun q hq ↦ ⟨.inr (.inr (up q hq)), .inr (up q hq)⟩, fun q hq ↦ .inl (obj_in oD (by rwa [rdi, rdx] at hq))⟩
  have e1 : st = ⟨st.data, Kraken.label! "memset"⟩ := by rw [← hpc]
  rw [e1]
  refine Eventually.bindR hcall fun s2 ⟨q1, q2, ⟨⟨d, ⟨_, hby, hso, hsv⟩, hsc⟩, hkp⟩, hdf2⟩ ↦ ?_
  rw [rdi, rdx] at hso hby
  rw [rsi] at hby
  refine cont s2 ⟨q1.trans hrt, fun r hr ↦ ?_, hdf2.trans hdf.symm, hkp, fun a ha ↦ ?_⟩ (by rw [q2, sp]; bv_omega) fun i hi ↦ ?_
  · refine hsv.1 r ?_
    cases r <;> first | rfl | exact absurd (by simp [callCh]) hr
  · refine (hsc a fun hn ↦ ha ?_).trans (hso a fun hn ↦ ha (.inl (.inl hn)))
    have h3 := sc.1 hn
    by_cases hb : a.toNat + 1912 < (rspOf x.m0).toNat
    · exact .inl (.inr ⟨(hg.scrR a).2 (by omega), by rw [hz]; exact hb⟩)
    · exact .inr ⟨_, List.mem_singleton.2 rfl, by unfold FrR; omega⟩
  · rw [hsc _ fun hn ↦ offStk (inRange_ofNat hi (by unfold NoWrap at nD; omega)) (by have := sc.1 hn; omega), hby i (by rw [List.length_replicate]; exact hi), List.getElem_replicate]
    rfl

omit [Host] in
/-- Zeros as an accumulator. -/
theorem zero_prod {d : DataMem} {a : BitVec 64} {o n : Nat} (h : ∀ i < n, d.get? (a + BitVec.ofNat 64 i) = some 0) (ho : o + 384 ≤ n) : ProdW d (off a o) zeroU := fun l hl c hc g t ht ↦ by
  have := prodO_le hl hc g
  have e : off a o + BitVec.ofNat 64 (prodO l c g + t) = a + BitVec.ofNat 64 (o + (prodO l c g + t)) := by
    simp only [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [e, h _ (by omega), zeroU_half]
  exact congrArg some (show (0 : UInt8) = Sym.byteOf 0 t by unfold Sym.byteOf; simp)

@[expose] def fillCh : List Reg64 := [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11]

/-- **The new block is filled and stored in the slot, the accumulators cleared.** -/
theorem fill_step (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hpl : Placed Closure6Closure0Closure1.code k) {Sm : Nat} (hms : MemsetR tr x.Rd x.Wr Sm) (hS : Sm + 1888 ≤ x.S) (A : AtX x k 1281 st) (df : st.data.df = false) (hR : ∀ a, x.R a → st.data.dmem.get? a = x.m0.dmem.get? a)
    (oG : Obj x (gotAddr "memset") 8) (g0 : WAt x.m0.dmem (gotAddr "memset") 0 (Kraken.label! "memset").toBitVec) {p sl : BitVec 64} {n : Nat} (np : 0 < n) (nl : n < 2 ^ 52) (p0 : p ≠ 0) (oP : WObj x p (2048 * n)) (aP : p.toNat % 32 = 0) (oS : WObj x sl 1184) (ap : Apart p (2048 * n) sl 1184)
    (hax : (reg st.data .rax).setWidth 32 = 0) (f184 : FV x st.data 184 p) (f40 : FV x st.data 40 sl) (h14 : reg st.data .r14 = BitVec.ofNat 64 (32 * n)) {start stop : Nat} (hlt : start < stop) (h64 : stop < 2 ^ 64) (h12 : reg st.data .r12 = BitVec.ofNat 64 stop)
    (h15 : reg st.data .r15 = BitVec.ofNat 64 start) {R : MachineState → Prop}
    (cont : ∀ st', Did x (Host.addrOf (k + 36)) (.rsp :: fillCh) [(0, 32)] (fun a ↦ InRange p (2048 * n) a ∨ InRange sl 1184 a ∨ Low x a) st st' → AtX x k 36 st' → WAt st'.data.dmem sl 0 (BitVec.ofNat 64 (32 * n)) → WAt st'.data.dmem sl 8 p → WAt st'.data.dmem sl 16 (BitVec.ofNat 64 (32 * n)) →
      ProdW st'.data.dmem (off sl 32) zeroU → ProdW st'.data.dmem (off sl 416) zeroU → ProdW st'.data.dmem (off sl 800) zeroU → Eventually tr R st') : Eventually tr R st := by
  have hg := A.good
  have hz := A.fsz
  have hF : ∀ a : BitVec 64, False → x.O a := fun _ h ↦ h.elim
  have pn := oP.1
  unfold NoWrap at pn
  have ok := frontX_ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨-, k1⟩, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩ := ok
  let W : BitVec 64 → Prop := fun a ↦ InRange p (2048 * n) a ∨ InRange sl 1184 a ∨ Low x a
  have mn : ∀ {pc : Int64} {ch : List Reg64} {L : List (Nat × Nat)} {V : BitVec 64 → Prop} {s s' : MachineState}, Did x pc ch L V s s' → (ch.all fun r ↦ (Reg64.rsp :: fillCh).any (· == r)) = true → (∀ q' ∈ L, ∃ z ∈ [(0, 32)], z.1 ≤ q'.1 ∧ q'.2 ≤ z.2) → (∀ a, V a → W a) →
      Did x pc (.rsp :: fillCh) [(0, 32)] W s s' := fun d h1 h2 h3 ↦ d.mono (fun _ h ↦ mem_ch h1 h) h2 h3
  have t2 : ∀ {pc pc' : Int64} {s s' s'' : MachineState}, Did x pc (.rsp :: fillCh) [(0, 32)] W s s' → Did x pc' (.rsp :: fillCh) [(0, 32)] W s' s'' → Did x pc' (.rsp :: fillCh) [(0, 32)] W s s'' := fun h1 h2 ↦
    (h1.trans h2 (W'' := W) fun _ h ↦ h.elim id id).mono (fun r hr ↦ by simpa only [List.mem_append, or_self] using hr) (fun q hq ↦ ⟨q, hq, Nat.le_refl _, Nat.le_refl _⟩) fun _ h ↦ h
  have l32 : ∀ q' ∈ [(0, 32)], q'.2 ≤ x.fsz + 8 := by rw [hz]; decide
  have hW : ∀ a, W a → x.O a ∨ Low x a := fun a h ↦ by
    rcases h with h | h | h
    exacts [.inl (obj_in oP h), .inl (obj_in oS h), .inr h]
  -- past the checks
  obtain ⟨hr0, s0⟩ := A.ctl
  have e184 : (Sym.load 0 216 8).eval (cx.env (fr x []) st.data) = p := fv_eval A hr0 (o := 184) f184 (by decide)
  refine PSt.toX (vc := []) (L := []) (W := fun _ ↦ False) hlift hpl hr0 hg s0 (by simp) k1 ?_ (by simp [cx]) (by simp [cx]) fun s1 D1 r1 _ _ _ ↦ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [eax_eval]
      rw [show decide (((cx.env (fr x []) st.data).regs .rax).setWidth 32 = 0) = true from decide_eq_true hax]; decide
    · rw [zeroB, eval_test, e184, decide_eq_false p0]; decide
  have A1 := A.next D1 (by simp)
  obtain ⟨hr1, t1⟩ := A1.ctl
  have ax1 : reg s1.data .rax = p := (r1 (.rax, .load 0 216 8) (by simp)).trans e184
  have cx1 : reg s1.data .rcx = BitVec.ofNat 64 (32 * n) := (r1 (.rcx, .reg .r14) (by simp)).trans h14
  have h141 : reg s1.data .r14 = BitVec.ofNat 64 (32 * n) := (D1.regs _ (by simp)).trans h14
  refine PSt.toX (vc := []) (L := []) (W := fun _ ↦ False) hlift hpl hr1 hg t1 (by simp) k2 ?_ (by simp [cx]) (by simp [cx]) fun s2 D2 r2 _ _ _ ↦ ?_
  · intro q hq
    simp only [List.mem_singleton] at hq
    subst hq
    rw [show SBool.eval _ _ = _ from ev_zero (show (Sym.reg .r14).eval (cx.env (fr x []) s1.data) = _ from h141) (by omega) (by omega)]; decide
  have A2 := A1.next D2 (by simp)
  have dx2 : reg s2.data .rdx = off p (256 * 0) := (r2 (.rdx, .reg .rax) (by simp)).trans (ax1.trans (BitVec.add_zero _).symm)
  have si2 : reg s2.data .rsi = BitVec.ofNat 64 (32 * n - 4 - 4 * 0) := by
    refine (r2 (.rsi, .bin .add .W64 (.reg .r14) (.lit 18446744073709551612)) (by simp)).trans ((ev_add (show (Sym.reg .r14).eval (cx.env (fr x []) s1.data) = _ from h141) (ev_lit 18446744073709551612)).trans ?_)
    rw [show 32 * n + 18446744073709551612 = (32 * n - 4 - 4 * 0) + 2 ^ 64 by omega, BitVec.ofNat_add]
    exact BitVec.add_zero _
  -- the loop
  have loop : ∀ (m i : Nat) (s : MachineState), i + m + 2 = 8 * n → AtX x k 1308 s → reg s.data .rdx = off p (256 * i) → reg s.data .rsi = BitVec.ofNat 64 (32 * n - 4 - 4 * i) →
      (∀ s', Did x (Host.addrOf (k + 1328)) [.rdx, .rsi] [] (InRange p (2048 * n)) s s' → reg s'.data .rdx = off p (256 * (8 * n - 1)) → Eventually tr R s') → Eventually tr R s := by
    intro m
    have one : ∀ (i : Nat) (s : MachineState), i + 2 ≤ 8 * n → AtX x k 1308 s → reg s.data .rdx = off p (256 * i) → reg s.data .rsi = BitVec.ofNat 64 (32 * n - 4 - 4 * i) →
        (∀ s', Did x (Host.addrOf (k + if i + 2 = 8 * n then 1328 else 1308)) [.rdx, .rsi] [] (InRange p (2048 * n)) s s' → reg s'.data .rdx = off p (256 * (i + 1)) → reg s'.data .rsi = BitVec.ofNat 64 (32 * n - 4 - 4 * (i + 1)) → Eventually tr R s') → Eventually tr R s := by
      intro i s hi As hdx hsi ct
      have oB := oP.part (o := 256 * i) (m := 256) (by decide) (by omega)
      let rest : List (BitVec 64 × Nat) := [(off p (256 * i), 256)]
      have hr : Rgs x xf4 (fr x rest) := by
        refine As.rgs (by decide) (fun r a n' hb ↦ ?_) fun r hr r' hr' h h' ↦ ?_
        · have hi : r < 1 := (List.getElem?_eq_some_iff.1 hb).1
          interval_cases r
          cases hb
          exact ⟨fun h ↦ absurd h (by decide), fun _ ↦ oB⟩
        · have h1 : r < 1 := hr
          have h2 : r' < 1 := hr'
          omega
      have s0 : PSt xf4 (fr x rest) k 1308 s.data [] (fun _ ↦ 0) [] s := by
        refine hr.start hg As.kept As.pc ⟨rfl, rfl, trivial⟩ (fun _ hm ↦ by cases hm) ?_ ?_ (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm)
        · simp only [xf4, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨As.rsp.trans (rsp_x x), hdx.trans (BitVec.add_zero _).symm⟩
        · simp only [xf4, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          refine ⟨As.al0, align32 rfl ?_⟩
          rw [ProverX64V3Clmul.KeccakGkr.StepSums.toNat_off oP.1 (by omega)]; omega
      have em : m4S.eval (xf4.env (fr x rest) s.data) = BitVec.ofNat 64 (32 * n - 4 - 4 * (i + 1)) := by
        refine (ev_add (ev_lit 18446744073709551612) (show (Sym.reg .rsi).eval (xf4.env (fr x rest) s.data) = _ from hsi)).trans ?_
        rw [show 18446744073709551612 + (32 * n - 4 - 4 * i) = (32 * n - 4 - 4 * (i + 1)) + 2 ^ 64 by omega, BitVec.ofNat_add]
        exact BitVec.add_zero _
      have ok : filX (if i + 2 = 8 * n then 1328 else 1308) (decide (i + 2 = 8 * n)) = true := by
        by_cases h0 : i + 2 = 8 * n
        · simp only [h0, ite_true, decide_true]; exact k4
        · simp only [h0, ite_false, decide_false]; exact k3
      refine PSt.toX (vc := []) (L := []) (W := InRange p (2048 * n)) hlift hpl hr hg s0 (by simp) ok ?_ (by simp [xf4]) ?_ fun s1 D1 r1 _ _ _ ↦ ct s1 D1 ?_ ((r1 (.rsi, m4S) (by simp)).trans em)
      · intro q hq
        simp only [List.mem_singleton] at hq
        subst hq
        rw [ev_not, ev_eq em (ev_lit 0) (by omega) (by decide)]
        by_cases h0 : i + 2 = 8 * n
        · rw [decide_eq_true h0, decide_eq_true (by omega)]; decide
        · rw [decide_eq_false h0, decide_eq_false (by omega)]; decide
      · intro q hq _ a n' hb u h1 h2
        simp only [xf4, List.mem_singleton] at hq
        subst hq
        cases hb
        dsimp only at h1 h2
        exact in_sub oP.1 (by decide) (by omega) ((Sym.inRange_iff oB.1).2 (by omega))
      · refine (r1 (.rdx, .ptr 1 256) (by simp)).trans ?_
        show off (off p _) 256 = _
        rw [offs]
        exact congrArg (off p) (by omega)
    induction m with
    | zero =>
      intro i s hi As hdx hsi ct
      refine one i s (by omega) As hdx hsi fun s' D e1 _ ↦ ct s' ?_ (e1.trans (congrArg (off p) (by omega)))
      rwa [ite_eq_left (by omega)] at D
    | succ m ih =>
      intro i s hi As hdx hsi ct
      refine one i s (by omega) As hdx hsi fun s' D e1 e2 ↦ ?_
      rw [ite_eq_right (by omega)] at D
      refine ih (i + 1) s' (by omega) (As.next D (by simp)) e1 e2 fun s2 D2 ↦ ct s2 ?_
      exact (D.trans D2 (W'' := InRange p (2048 * n)) fun _ h ↦ h.elim id id).mono (by simp) (by simp) fun _ h ↦ h
  refine loop (8 * n - 2) 0 s2 (by omega) A2 dx2 si2 fun s3 D3 dx3 ↦ ?_
  have A3 := A2.next D3 (by simp)
  have g3 : ∀ {r}, r ∉ [Reg64.rdx, .rsi] → s3.data.regs.get64 r = s1.data.regs.get64 r := fun hr ↦ (D3.regs _ hr).trans (D2.regs _ hr)
  have R3 : ∀ a, x.R a → s3.data.dmem.get? a = x.m0.dmem.get? a := fun a ha ↦ (D3.read hg (by simp) (fun a h ↦ obj_in oP h) ha).trans ((D2.read hg (by simp) hF ha).trans ((D1.read hg (by simp) hF ha).trans (hR a ha)))
  have f40' : FV x s3.data 40 sl := ((f40.did D1 hg hz hF (by decide)).did D2 hg hz hF (by decide)).did D3 hg hz (fun a h ↦ obj_in oP h) (by decide)
  -- the slot
  have oB := oP.part (o := 256 * (8 * n - 1)) (m := 256) (by decide) (by omega)
  let rest : List (BitVec 64 × Nat) := [(off p (256 * (8 * n - 1)), 256), (sl, 1184), (gotAddr "memset", 8)]
  have hr : Rgs x xe (fr x rest) := by
    have a1 : Apart (off p (256 * (8 * n - 1))) 256 sl 1184 := by
      have := apart_sub (o := 256 * (8 * n - 1)) (m := 256) (o' := 0) (m' := 1184) oP oS ap (by decide) (by decide) (by omega) (by decide)
      rwa [show off sl 0 = sl from BitVec.add_zero _] at this
    refine rgs_ap (F := 1912) A3.fsz (by decide) (fun r a n' hb ↦ ?_) fun r a n' r' a' n'' hb hb' hne h h' ↦ ?_
    · have hi : r < 3 := (List.getElem?_eq_some_iff.1 hb).1
      interval_cases r <;> cases hb
      exacts [⟨fun h ↦ absurd h (by decide), fun _ ↦ oB⟩, ⟨fun h ↦ absurd h (by decide), fun _ ↦ oS⟩, ⟨fun _ ↦ oG, fun h ↦ absurd (by decide) h⟩]
    · have h5 : ∀ r < 3, r + 1 ∉ xe.ro → r = 0 ∨ r = 1 := by decide
      rcases h5 r (List.getElem?_eq_some_iff.1 hb).1 h with rfl | rfl <;> rcases h5 r' (List.getElem?_eq_some_iff.1 hb').1 h' with rfl | rfl <;>
        first | exact absurd rfl hne | (cases hb; cases hb'; first | exact a1 | exact apart_symm a1)
  have s3' : PSt xe (fr x rest) k 1328 s3.data [] (fun _ ↦ 0) [] s3 := by
    refine hr.start hg A3.kept A3.pc ⟨rfl, rfl, rfl, rfl, trivial⟩ ?_ ?_ ?_ ?_ ?_ (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm)
    · simp only [xe, List.mem_singleton, forall_eq]; rfl
    · simp only [xe, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨A3.rsp.trans (rsp_x x), dx3.trans (BitVec.add_zero _).symm⟩
    · simp only [xe, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨A3.al0, align32 rfl ?_⟩
      rw [ProverX64V3Clmul.KeccakGkr.StepSums.toNat_off oP.1 (by omega)]; omega
    · simp only [xe, List.mem_singleton, forall_eq]
      exact (fv_eval A3 hr (o := 40) f40' (by decide)).trans (BitVec.add_zero _).symm
    · simp only [xe, List.mem_singleton, forall_eq]
      intro i hi
      exact (R3 _ (by have := oG.2.2 (0 + i) (by omega); exact this)).trans (g0 i hi)
  refine PSt.toC (L := [(24, 32)]) (W := fun a ↦ InRange p (2048 * n) a ∨ InRange sl 1184 a) hlift hpl hr hg s3' k5 (by simp) (by simp [xe]) ?_ fun s4 D4 rt r4 m4 ↦ ?_
  · intro q hq h0 a n' hb u h1 h2
    simp only [xe, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact absurd h0 (by decide)
    · cases hb
      dsimp only at h1 h2
      exact .inl (in_sub oP.1 (by decide) (by omega) ((Sym.inRange_iff oB.1).2 (by omega)))
    · cases hb
      exact .inr ((Sym.inRange_iff oS.1).2 (by dsimp only at h1 h2; omega))
  have wf4 := hr.wf hg (d := s4.data) (A3.kept.trans D4.kept)
  have o0 : off sl 0 = sl := BitVec.add_zero _
  have oA := oS.part (o := 32) (m := 1152) (by decide) (by decide)
  have pS : ∀ {o : Nat} {s : Sym} {v : BitVec 64}, (Loc.mem 2 o, s) ∈ ([(.mem 2 0, .reg .rcx), (.mem 2 8, .reg .rax), (.mem 2 16, .reg .r14)] : List (Loc × Sym)) → o + 8 ≤ 1184 → s.eval (retEnv xe (fr x rest) s3.data (Host.addrOf (k + 1355))) = v → WAt s4.data.dmem sl o v := fun {o s v} hm ho hv ↦ by
    have h1 := (m4 _ hm).trans hv
    have h1 : xe.at (fr x rest) s4.data (.mem 2 (0 + o)) = v := by rw [Nat.zero_add]; exact h1
    have := wAt_of_at wf4 (r := 2) (o := 0) (n := 1184) (a := sl) rfl h1 (by omega)
    rwa [o0] at this
  have w0 : WAt s4.data.dmem sl 0 (BitVec.ofNat 64 (32 * n)) := pS (s := .reg .rcx) (by simp) (by decide) ((g3 (by simp)).trans cx1)
  have w8 : WAt s4.data.dmem sl 8 p := pS (s := .reg .rax) (by simp) (by decide) ((g3 (by simp)).trans ax1)
  have w16 : WAt s4.data.dmem sl 16 (BitVec.ofNat 64 (32 * n)) := pS (s := .reg .r14) (by simp) (by decide) ((g3 (by simp)).trans h141)
  refine memset_m hms hg hz hS oA D4.pc rt ((r4 (.rsp, .ptr 0 24) (by simp)).trans (by show rspOf x.m0 - 1912#64 + 24#64 = _; bv_omega)) (D4.df.trans (D3.df.trans (D2.df.trans (D1.df.trans df)))) (A3.kept.trans D4.kept) ((r4 (.rdi, .bin .add .W64 (.load 0 72 8) (.lit 32)) (by simp)).trans ?_)
    (by rw [show reg s4.data .rdx = _ from r4 (.rdx, .lit 1152) (by simp)]; rfl) (r4 (.rsi, .lit 0) (by simp)) fun s5 D5 sp5 z5 ↦ ?_
  · refine (congrArg (BinOp.apply .add .W64 · 32#64) (fv_eval A3 hr (o := 40) f40' (by decide))).trans ?_
    simp only [BinOp.apply, low_W64, ext_W64]
  have D15 := t2 (t2 (t2 (t2 (mn D1 (by decide) (by simp) fun _ h ↦ h.elim) (mn D2 (by decide) (by simp) fun _ h ↦ h.elim)) (mn D3 (by decide) (by simp) fun _ h ↦ .inl h)) (mn D4 (by decide) (by simp) fun _ h ↦ h.elim .inl fun h ↦ .inr (.inl h)))
    (mn D5 (by decide) (by simp) fun _ h ↦ h.elim (fun h ↦ .inr (.inl (in_sub oS.1 (by decide) (by decide) h))) fun h ↦ .inr (.inr h))
  have A5 : AtX x k 1355 s5 := ⟨hg, hz, A.al, A.kept.trans D15.kept, D15.pc, sp5⟩
  obtain ⟨hr5, t5⟩ := A5.ctl
  have q12 := (D15.regs .r12 (by simp [fillCh])).trans h12
  have q15 := (D15.regs .r15 (by simp [fillCh])).trans h15
  refine PSt.toX (vc := []) (L := []) (W := fun _ ↦ False) hlift hpl hr5 hg t5 (by simp) k6 ?_ (by simp [cx]) (by simp [cx]) fun s6 D6 _ _ _ _ ↦ ?_
  · intro q hq
    simp only [List.mem_singleton] at hq
    subst hq
    have el : goB.eval (cx.env (fr x []) s5.data) = true := (eval_ult (show (Sym.reg .r15).eval (cx.env (fr x []) s5.data) = _ from q15) (show (Sym.reg .r12).eval (cx.env (fr x []) s5.data) = _ from q12) (by omega) h64).trans (decide_eq_true hlt)
    rw [el]; decide
  have keep : ∀ {o : Nat} {v : BitVec 64}, o + 8 ≤ 32 → WAt s4.data.dmem sl o v → WAt s6.data.dmem sl o v := fun {o v} ho hv ↦ hv.of_agree fun i hi ↦ by
    have hb : InRange sl 1184 (sl + BitVec.ofNat 64 (o + i)) := inRange_ofNat (by omega) (by decide)
    have e1 : (sl + BitVec.ofNat 64 (o + i)).toNat = sl.toNat + (o + i) := ProverX64V3Clmul.KeccakGkr.StepSums.toNat_off oS.1 (by omega)
    have e2 : (off sl 32).toNat = sl.toNat + 32 := ProverX64V3Clmul.KeccakGkr.StepSums.toNat_off oS.1 (by decide)
    refine (D6.own hg (by simp) (obj_in oS hb) fun h ↦ h).trans (D5.same _ fun hn ↦ ?_)
    rcases hn with (hn | hn) | ⟨z, hz', hn⟩
    · have := (Sym.inRange_iff oA.1).1 hn
      omega
    · exact low_own hg (obj_in oS hb) hn
    · exact (hg.owns _ (obj_in oS hb)).2 (frR_scr hg (l32 z hz') hn)
  have z6 : ∀ i < 1152, s6.data.dmem.get? (off sl 32 + BitVec.ofNat 64 i) = some 0 := fun i hi ↦ (D6.own hg (by simp) (oA.2.2 i hi) fun h ↦ h).trans (z5 i hi)
  have zp : ∀ o, o + 384 ≤ 1152 → ProdW s6.data.dmem (off sl (32 + o)) zeroU := fun o ho ↦ by rw [← offs]; exact zero_prod z6 ho
  exact cont s6 (t2 D15 (mn D6 (by decide) (by simp) fun _ h ↦ h.elim)) (A5.next D6 (by simp)) (keep (by decide) w0) (keep (by decide) w8) (keep (by decide) w16) (zp 0 (by decide)) (zp 384 (by decide)) (zp 768 (by decide))

end

end ProverAsm.Bus.X64.Table.Exp
