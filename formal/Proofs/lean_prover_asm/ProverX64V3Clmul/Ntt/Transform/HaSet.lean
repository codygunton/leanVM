module

public import ProverX64V3Clmul.Ntt.Transform.HaSetWalk
import all ProverX64V3Clmul.Ntt.Transform.HaSetWalk
import ProverAsm.Heavy

/-!
# `transform`: `hand_over`'s setup, on the machine

`hand_setup` runs 1160 to the call of `__tls_get_addr@PLT`, `hand_flag` the return of the call to the dispatch (1246) or
to the inline loop (1356). Both speak of the machine alone, `B` the frame's base.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Keep (topoT')

set_option Elab.async false

@[expose] public section

/-- **At the call of `__tls_get_addr@PLT`** at 1230, before it runs, from `d0` at 1160: the call's address and RSP, the
task count in R14, the job's words in the frame, and the rest of memory as before. -/
structure HandTls [Host] (k : Nat) (B : BitVec 64) (tasks : Nat) (words : List (Nat × Nat)) (d0 : MachineData)
    (st : MachineState) : Prop where
  pc : st.pc = Kraken.label! "__tls_get_addr@PLT"
  ret : retOf st.data = Host.addrOf (k + 1231)
  rsp : rspOf st.data = B
  rdi : reg st.data .rdi = addrOf inTaskTlsIndexLabel
  rbp : reg st.data .rbp = reg d0 .rbp
  tasks : reg st.data .r14 = BitVec.ofNat 64 tasks
  df : st.data.df = d0.df
  kept : Kept d0.dmem st.data.dmem
  same : SameOutside d0.dmem st.data.dmem (InRange B 632)
  frame : ∀ i < 632, (∀ ab ∈ hsRanges, ¬ (ab.1 ≤ i ∧ i < ab.2)) →
    st.data.dmem.get? (B + BitVec.ofNat 64 i) = d0.dmem.get? (B + BitVec.ofNat 64 i)
  words : ∀ y ∈ words, WordAt st.data.dmem (B + BitVec.ofNat 64 y.1) 8 y.2

/-- **After the test of `IN_TASK`**, from `d0` at 1231: the flag set, its address at `(%rsp)`, the registers kept. -/
structure HandFlag [Kraken.Labels] (B it : BitVec 64) (d0 d : MachineData) : Prop where
  rsp : rspOf d = B + 8#64
  rbp : reg d .rbp = reg d0 .rbp
  tasks : reg d .r14 = reg d0 .r14
  df : d.df = d0.df
  kept : Kept d0.dmem d.dmem
  same : SameOutside d0.dmem d.dmem fun q => InRange (B + BitVec.ofNat 64 8) 8 q ∨ InRange it 1 q
  itw : WordAt d.dmem (B + BitVec.ofNat 64 8) 8 it.toNat
  set : d.dmem.get? it = some 1

end

public section

section
variable [Host] {k : Nat} {B : BitVec 64}

/-- **From 1160 to the call**, `T` threads, `N ≤ deep_start`: `n` the row's words, `len` the window's. -/
theorem hand_setup (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) {st : MachineState}
    {win w sd : BitVec 64} {T N n len first : Nat}
    (hwf : ∀ q r, (hsEnv k B win q r st.data).WFRo) (hpc : st.pc = Host.addrOf (k + 1160))
    (hsp : rspOf st.data = B + 8#64) (h24 : WordAt st.data.dmem (B + BitVec.ofNat 64 24) 8 win.toNat)
    (h32 : WordAt st.data.dmem (B + BitVec.ofNat 64 32) 8 N) (h72 : WordAt st.data.dmem (B + BitVec.ofNat 64 72) 8 n)
    (h312 : WordAt st.data.dmem (B + BitVec.ofNat 64 312) 8 sd.toNat) (ht : TopologyAt T st.data.dmem)
    (hT : T < 2 ^ 60) (hw : WordAt st.data.dmem win 8 w.toNat)
    (hw8 : WordAt st.data.dmem (win + BitVec.ofNat 64 8) 8 len)
    (hw24 : WordAt st.data.dmem (win + BitVec.ofNat 64 24) 8 first) (hdx : 0 < (reg st.data .rdx).toNat)
    (hN : N ≤ (reg st.data .rdx).toNat) (h63 : N ≤ 63) (hn : 0 < n) (hlen : len < 2 ^ 64) (hfirst : first < 2 ^ 64)
    (hch : n * 2 ^ handLog T N < 2 ^ 64) (hmod : len % (n * 2 ^ handLog T N) = 0) :
    Eventually (step1 Host.exe) (HandTls k B (len / (n * 2 ^ handLog T N))
      (hoWords B w sd (reg st.data .r13) (handLog T N) n len first) st.data) st := by
  obtain ⟨perf, eff, t0, t8, t16, rfl, t1⟩ := ht
  generalize hlr : handLog (perf + eff) N = lr at hch hmod ⊢
  have hc0 : 0 < n * 2 ^ lr := Nat.mul_pos hn (Nat.two_pow_pos _)
  generalize hE : hsEnv k B win (BitVec.ofNat 64 (len / (n * 2 ^ lr))) (BitVec.ofNat 64 0) st.data = E
  have hwf : E.WFRo := by rw [← hE]; exact hwf _ _
  have hr0 : E.regions[0]? = some (B, 632) := by rw [← hE]; rfl
  have hb0 : E.base 0 = B := by rw [← hE]; rfl
  have hb1 : E.base 1 = addrOf topologyLabel := by rw [← hE]; rfl
  have hb2 : E.base 2 = win := by rw [← hE]; rfl
  have hmem : E.mem0 = st.data.dmem := by rw [← hE]; rfl
  have hv56 : E.vars 56 = BitVec.ofNat 64 (len / (n * 2 ^ lr)) := by rw [← hE]; rfl
  have hv57 : E.vars 57 = BitVec.ofNat 64 0 := by rw [← hE]; rfl
  have hregs : ∀ r, E.regs r = st.data.regs.get64 r := fun _ => by rw [← hE]; rfl
  have hret : E.ret = (Host.addrOf (k + 1231)).toBitVec := by rw [← hE]; rfl
  have hdfE : E.df = st.data.df := by rw [← hE]; rfl
  have ld : ∀ {r o m v : Nat} {b : BitVec 64}, E.base r = b → WordAt st.data.dmem (b + BitVec.ofNat 64 o) m v →
      E.load r o m = BitVec.ofNat 64 v := fun hb hw =>
    ProverX64V3Clmul.Trace.eval_load (by rw [hmem, hb]; exact hw)
  have z : ∀ {a : BitVec 64} {m v : Nat}, WordAt st.data.dmem a m v → WordAt st.data.dmem (a + BitVec.ofNat 64 0) m v :=
    fun {a m v} hw => by rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a]; exact hw
  have l0 : E.load 1 0 8 = BitVec.ofNat 64 perf := ld hb1 (z t0)
  have l8 : E.load 1 8 8 = BitVec.ofNat 64 eff := ld hb1 t8
  have l16 : E.load 1 16 4 = BitVec.ofNat 64 0 := ld hb1 t16
  have l24 : E.load 0 24 8 = win := (ld hb0 h24).trans (ProverX64V3Clmul.Trace.ofNat_toNat' _)
  have l32 : E.load 0 32 8 = BitVec.ofNat 64 N := ld hb0 h32
  have l72 : E.load 0 72 8 = BitVec.ofNat 64 n := ld hb0 h72
  have l312 : E.load 0 312 8 = sd := (ld hb0 h312).trans (ProverX64V3Clmul.Trace.ofNat_toNat' _)
  have w0 : E.load 2 0 8 = w := (ld hb2 (z hw)).trans (ProverX64V3Clmul.Trace.ofNat_toNat' _)
  have w8 : E.load 2 8 8 = BitVec.ofNat 64 len := ld hb2 hw8
  have w24 : E.load 2 24 8 = BitVec.ofNat 64 first := ld hb2 hw24
  obtain ⟨n0, n1, n2⟩ := npo4_eval l0 l8 t1 hT
  have elr : lrS.eval E = BitVec.ofNat 64 lr := (lr_eval l0 l8 t1 hT h63 l32).trans (by rw [hlr])
  have lr63 : lr ≤ 63 := by
    rw [← hlr]
    exact Nat.le_trans (Nat.sub_le _ _) h63
  have ech : chunkS.eval E = BitVec.ofNat 64 (n * 2 ^ lr) := by
    show BinOp.apply .shl .W64 (E.load 0 72 8) (lrS.eval E) = _
    rw [l72, elr, shl_nat (by omega) hch]
  have ebad : ∀ x ∈ hsBad, x.1.eval E = !x.2 := by
    have dx : E.regs .rdx = reg st.data .rdx := hregs _
    intro x hx
    simp only [hsBad, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (E.regs .rdx) (E.regs .rdx)) (BitVec.ofNat 64 0) = false
      rw [dx, cmp_eq_nat]
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]
      exact decide_eq_false (Nat.pos_iff_ne_zero.mp hdx)
    · show (!CmpOp.apply .ult .W64 (E.load 0 32 8) (E.regs .rdx) &&
        !CmpOp.apply .eq .W64 (E.load 0 32 8) (E.regs .rdx)) = false
      rw [dx, l32, cmp_ult, cmp_eq_nat, toNat_small (show N < 2 ^ 64 by omega)]
      rcases Nat.lt_or_eq_of_le hN with h | h
      · rw [decide_eq_true h]
        rfl
      · rw [decide_eq_true h, Bool.not_true, Bool.and_false]
    · show (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (E.load 1 16 4) (E.load 1 16 4)) (BitVec.ofNat 64 0)) = false
      rw [l16]
      rfl
    · show CmpOp.apply .eq .W64 (npo4S.eval E) (BitVec.ofNat 64 0) = false
      rw [n0, ProverAsm.Commit.X64.Keep.eq_nat n2 (by decide)]
      exact decide_eq_false (by omega)
    · show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (chunkS.eval E) (chunkS.eval E)) (BitVec.ofNat 64 0) = false
      rw [ech, cmp_eq_nat]
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]
      rw [toNat_small hch]
      exact decide_eq_false (by simp only [BitVec.toNat_ofNat, Nat.zero_mod]; omega)
  have hm0 : Match E hsS st.data := by
    rw [← hE]
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, trivial⟩ trivial ⟨?_, trivial⟩
    · show reg st.data .rsp = B + BitVec.ofInt 64 8
      exact hsp
    · rw [hsEnv] at hE
      rw [hE]
      show E.load 0 24 8 = E.base 2 + BitVec.ofInt 64 0
      rw [l24, hb2, ProverX64V3Clmul.Trace.add_ofInt_zero]
  -- the state at the call
  have fin : ∀ {q : Sym} {S : SState} {s : MachineState}, hsCall q S = true →
      q.eval E = BitVec.ofNat 64 (len / (n * 2 ^ lr)) → Match E S s.data →
      Stop.Ok E k s (.call "__tls_get_addr@PLT" 1231) → HandTls k B (len / (n * 2 ^ lr))
        (hoWords B w sd (reg st.data .r13) lr n len first) st.data s := fun {q S s} hg hq hm hs => by
    simp only [hsCall, Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩ := hg
    have W : ∀ {o v : Nat} {x : Sym}, (o, x) ∈ hsWords → o + 8 ≤ 632 → (x.eval E).toNat = v →
        WordAt s.data.dmem (B + BitVec.ofNat 64 o) 8 v := fun {o v x} hx ho e => by
      rw [← e]
      exact ProverX64V3Clmul.Trace.wordAt_of_bytesAt
        (hm.bytesAt_write hr0 ho (ProverX64V3Clmul.Runtime.wroteAt_get (List.all_eq_true.mp g7 _ hx)))
    have P : ∀ o : Nat, (Sym.ptr 0 (o : Int)).eval E = B + BitVec.ofNat 64 o := fun o => by
      show E.base 0 + BitVec.ofInt 64 (o : Int) = _
      rw [hb0, BitVec.ofInt_natCast]
    refine ⟨hs.1, hs.2, ?_, hm.regs .rdi _ g2, (hm.regs .rbp _ g3).trans (hregs _), (hm.regs .r14 _ g4).trans ?_,
      hm.df.trans hdfE, fun q hq => hm.kept_ro hwf q (by rw [hmem]; exact hq), fun q hq => ?_, fun i hi hw => ?_, ?_⟩
    · refine (hm.regs .rsp _ g1).trans ((P 0).trans ?_)
      exact BitVec.add_zero B
    · exact r14_eval hq hv57
    · refine (ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf g5 fun r hr b sz hb hin => ?_).trans (by rw [hmem])
      obtain rfl := List.mem_singleton.mp hr
      rw [hr0] at hb
      cases hb
      exact hq hin
    · have h := hm.mem 0 B 632 hr0 i hi
      unfold memByte at h
      rw [ProverX64V3Clmul.Runtime.keepsOff_none g6 hi hw] at h
      exact h.trans (by rw [hmem])
    · intro y hy
      simp only [hoWords, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact W (x := lrS) (by simp [hsWords]) (Nat.le_of_ble_eq_true rfl) (by rw [elr, toNat_small (by omega)])
      · exact W (x := .load 2 24 8) (by simp [hsWords]) (Nat.le_of_ble_eq_true rfl)
          ((congrArg BitVec.toNat w24).trans (toNat_small hfirst))
      · exact W (x := .load 0 312 8) (by simp [hsWords]) (Nat.le_of_ble_eq_true rfl) (congrArg BitVec.toNat l312)
      · exact W (x := .reg .r13) (by simp [hsWords]) (Nat.le_of_ble_eq_true rfl) (congrArg BitVec.toNat (hregs _))
      · exact W (x := .ptr 0 128) (by simp [hsWords]) (Nat.le_of_ble_eq_true rfl) (congrArg BitVec.toNat (P 128))
      · exact W (x := .ptr 0 152) (by simp [hsWords]) (Nat.le_of_ble_eq_true rfl) (congrArg BitVec.toNat (P 152))
      · exact W (x := .ptr 0 328) (by simp [hsWords]) (Nat.le_of_ble_eq_true rfl) (congrArg BitVec.toNat (P 328))
      · exact W (x := .load 2 0 8) (by simp [hsWords]) (Nat.le_of_ble_eq_true rfl) (congrArg BitVec.toNat w0)
      · exact W (x := chunkS) (by simp [hsWords]) (Nat.le_of_ble_eq_true rfl) (by rw [ech, toNat_small hch])
      · exact W (x := .load 2 8 8) (by simp [hsWords]) (Nat.le_of_ble_eq_true rfl)
          ((congrArg BitVec.toNat w8).trans (toNat_small hlen))
      · exact W (x := .ptr 0 296) (by simp [hsWords]) (Nat.le_of_ble_eq_true rfl) (congrArg BitVec.toNat (P 296))
      · exact W (x := .ptr 0 216) (by simp [hsWords]) (Nat.le_of_ble_eq_true rfl) (congrArg BitVec.toNat (P 216))
      · exact W (x := .ptr 0 88) (by simp [hsWords]) (Nat.le_of_ble_eq_true rfl) (congrArg BitVec.toNat (P 88))
  obtain ⟨lv, hwk, hok⟩ : ∃ lv, run AdditiveNttF64Transform.code jt hsCuts 1160 hsS = some lv ∧
      ProverX64V3Clmul.DispKit.leavesOk hsGood hsBad lv = true := ⟨_, wSetH, by decide +kernel⟩
  refine walk_cases hk hwk hwf (ProverX64V3Clmul.DispKit.leavesOk_retOk hok) hpc hm0 fun lf hlf s h' => ?_
  obtain ⟨hm, hcs, hpc'⟩ := h'
  have hg := ProverX64V3Clmul.DispKit.leaf_good hok ebad hlf hcs
  simp only [hsGood, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hg
  obtain ⟨hS, hg⟩ := hg
  rw [hS] at hm
  have rax : s.data.regs.get64 .rax = BitVec.ofNat 64 len :=
    (hm.regs .rax _ (show wSetH.S3.reg .rax = some (.load 2 8 8) by decide +kernel)).trans w8
  have rcx : s.data.regs.get64 .rcx = BitVec.ofNat 64 (n * 2 ^ lr) :=
    (hm.regs .rcx _ (show wSetH.S3.reg .rcx = some chunkS by decide +kernel)).trans ech
  have rdx : s.data.regs.get64 .rdx = 0 := hm.regs .rdx _ (show wSetH.S3.reg .rdx = some (.lit 0) by decide +kernel)
  obtain ⟨d, pc⟩ := s
  rcases hg with hst | ⟨hst, hsm⟩
  · -- 1213, `divq %rcx`
    rw [hst] at hpc'
    change pc = Host.addrOf (k + 1213) at hpc'
    subst hpc'
    obtain ⟨hq, hr⟩ := ProverAsm.Commit.X64.Absorb.div64_apply _ _ hlen hch
    refine Eventually.bind (step_div (Or.inr rfl) (r := .rcx) (i := 56) (j := 57)
      (placed_infix hk (show AdditiveNttF64Transform.code[1213]? = some (divDir .W64 .rcx) by decide +kernel)) hm
      (by rw [rdx]; rfl) (by rw [rcx]; exact ProverAsm.Commit.X64.Absorb.ofNat_ne hch hc0)
      (by rw [rax, rcx, hq]; exact hv56) (by rw [rax, rcx, hr, hmod]; exact hv57)) fun _ ⟨hps, hms⟩ => ?_
    exact walk_then hk wDivQ hwf ⟨hret, trivial⟩ (by rw [hps]) hms
      ⟨fun _ ⟨hm', _, hpc'⟩ => .done _ (fin (q := .var 56) (by decide +kernel) hv56 hm' hpc'), trivial⟩
  · -- 1218, `divl %ecx`: the dividend and the divisor are below `2^32`
    rw [hst] at hpc'
    change pc = Host.addrOf (k + 1218) at hpc'
    subst hpc'
    have h1 : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 (E.load 2 8 8) (chunkS.eval E))
        (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = true := mem_of_allOf hcs hsm
    rw [w8, ech, ProverAsm.Commit.X64.Absorb.shr_or_eq_zero hlen hch, decide_eq_true_eq] at h1
    obtain ⟨hq, hr⟩ := ProverAsm.Commit.X64.Keep.udiv32_nat h1.1 h1.2
    refine Eventually.bind (step_div (Or.inl rfl) (r := .rcx) (i := 56) (j := 57)
      (placed_infix hk (show AdditiveNttF64Transform.code[1218]? = some (divDir .W32 .rcx) by decide +kernel)) hm
      (by rw [rdx]; rfl) (by rw [rcx]; exact ProverAsm.Commit.X64.Absorb.low32_ne h1.2 hc0)
      (by rw [rax, rcx, hq]; exact hv56) (by rw [rax, rcx, hr, hmod]; exact hv57)) fun _ ⟨hps, hms⟩ => ?_
    exact walk_then hk wDivL hwf ⟨hret, trivial⟩ (by rw [hps]) hms
      ⟨fun _ ⟨hm', _, hpc'⟩ => .done _ (fin (q := .un .trunc .W32 (.var 56)) (by decide +kernel) (by
        show UnOp.apply .trunc .W32 (E.vars 56) = _
        rw [hv56, ProverAsm.Commit.X64.Absorb.trunc32_apply (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h1.1)]) hm'
          hpc'), trivial⟩

/-- **A walk from the return of the call**, `it` `IN_TASK`'s byte, which is `0`: it ends at a good leaf, whose
conditions on the task count and the threads hold. -/
theorem flag_run (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) {cuts : List Nat} {start : Nat}
    {good : Leaf → Bool} {lv : List Leaf} (hwk : run AdditiveNttF64Transform.code jt cuts start hfS = some lv)
    (hok : ProverX64V3Clmul.DispKit.leavesOk good hfBad lv = true) {st : MachineState} {it tb : BitVec 64}
    {T : Nat} (hwf : (hfEnv B it tb st.data).WFRo) (hpc : st.pc = Host.addrOf (k + start))
    (hsp : rspOf st.data = B + 8#64) (hax : reg st.data .rax = tb) (he : it = tb + addrOf inTaskDtpoffLabel)
    (h0 : st.data.dmem.get? it = some 0) (ht : TopologyAt T st.data.dmem) (hT : T < 2 ^ 60) :
    Eventually (step1 Host.exe) (fun s => ∃ lf, good lf = true ∧ Match (hfEnv B it tb st.data) lf.S s.data ∧
      Stop.Ok (hfEnv B it tb st.data) k s lf.stop ∧
      (∀ b, (oneB, b) ∈ lf.conds → decide ((reg st.data .r14).toNat < 2) = b) ∧
      ∀ b, (soloB, b) ∈ lf.conds → decide (T = 1) = b) st := by
  obtain ⟨perf, eff, t0, t8, t16, rfl, t1⟩ := ht
  generalize hE : hfEnv B it tb st.data = E at hwf ⊢
  have hb1 : E.base 1 = addrOf topologyLabel := by rw [← hE]; rfl
  have hmem : E.mem0 = st.data.dmem := by rw [← hE]; rfl
  have hregs : ∀ r, E.regs r = st.data.regs.get64 r := fun _ => by rw [← hE]; rfl
  have ld : ∀ {o m v : Nat}, WordAt st.data.dmem (addrOf topologyLabel + BitVec.ofNat 64 o) m v →
      E.load 1 o m = BitVec.ofNat 64 v := fun hw =>
    ProverX64V3Clmul.Trace.eval_load (by rw [hmem, hb1]; exact hw)
  have l0 : E.load 1 0 8 = BitVec.ofNat 64 perf := ld (by
    rw [show addrOf topologyLabel + BitVec.ofNat 64 0 = addrOf topologyLabel from BitVec.add_zero _]
    exact t0)
  have l8 : E.load 1 8 8 = BitVec.ofNat 64 eff := ld t8
  have l16 : E.load 1 16 4 = BitVec.ofNat 64 0 := ld t16
  have li : E.load 2 0 1 = BitVec.ofNat 64 0 := by
    rw [← hE]
    exact ProverX64V3Clmul.Ntt.HandOver.load_byte (v := 0) (env := hfEnv B it tb st.data) (r := 2) (fun i hi => by
      obtain rfl : i = 0 := by simpa using hi
      rw [show ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a from BitVec.add_zero]
      exact h0) (by decide)
  have eT : topoT'.eval E = BitVec.ofNat 64 (perf + eff) := by
    show BinOp.apply .add .W64 (E.load 1 8 8) (E.load 1 0 8) = _
    rw [l0, l8, ProverAsm.Commit.X64.Keep.add_nat, Nat.add_comm]
  have eOne : oneB.eval E = decide ((reg st.data .r14).toNat < 2) := by
    show CmpOp.apply .ult .W64 (E.regs .r14) (BitVec.ofNat 64 2) = _
    rw [hregs, cmp_ult]
    rfl
  have eSolo : soloB.eval E = decide (perf + eff = 1) := by
    show (CmpOp.apply .ult .W64 (topoT'.eval E) (BitVec.ofNat 64 1) ||
      CmpOp.apply .eq .W64 (topoT'.eval E) (BitVec.ofNat 64 1)) = _
    rw [eT, ProverAsm.Commit.X64.Keep.ult_nat (by omega) (by decide),
      ProverAsm.Commit.X64.Keep.eq_nat (by omega) (by decide), decide_eq_false (by omega), Bool.false_or]
  have ebad : ∀ x ∈ hfBad, x.1.eval E = !x.2 := by
    intro x hx
    simp only [hfBad, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · show (!CmpOp.apply .eq .W8 (E.load 2 0 1) (BitVec.ofNat 64 0)) = false
      rw [li]
      rfl
    · show (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (E.load 1 16 4) (E.load 1 16 4)) (BitVec.ofNat 64 0)) = false
      rw [l16]
      rfl
  have hm0 : Match E hfS st.data := by
    rw [← hE]
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ ⟨rfl, trivial⟩ trivial ⟨?_, trivial⟩
    · show reg st.data .rsp = B + BitVec.ofInt 64 8
      exact hsp
    · exact hax
    · show tb + addrOf inTaskDtpoffLabel = it + BitVec.ofInt 64 0
      rw [ProverX64V3Clmul.Trace.add_ofInt_zero]
      exact he.symm
  refine walk_cases hk hwk hwf (ProverX64V3Clmul.DispKit.leavesOk_retOk hok) hpc hm0 fun lf hlf s h' => ?_
  obtain ⟨hm, hcs, hpc'⟩ := h'
  refine .done _ ⟨lf, ProverX64V3Clmul.DispKit.leaf_good hok ebad hlf hcs, hm, hpc', fun b hb => ?_, fun b hb => ?_⟩
  · rw [← eOne]
    exact mem_of_allOf hcs hb
  · rw [← eSolo]
    exact mem_of_allOf hcs hb

/-- **From the return of the call to the dispatch**, `it` `IN_TASK`'s byte, which is `0`: at 1246 with two tasks and two
threads or more, else at the inline loop (1356). -/
theorem hand_flag (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) {st : MachineState} {it tb : BitVec 64}
    {T : Nat} (hwf : (hfEnv B it tb st.data).WFRo) (hpc : st.pc = Host.addrOf (k + 1231))
    (hsp : rspOf st.data = B + 8#64) (hax : reg st.data .rax = tb) (he : it = tb + addrOf inTaskDtpoffLabel)
    (h0 : st.data.dmem.get? it = some 0) (ht : TopologyAt T st.data.dmem) (hT : T < 2 ^ 60) :
    Eventually (step1 Host.exe) (fun st' => HandFlag B it st.data st'.data ∧
      ((st'.pc = Host.addrOf (k + 1246) ∧ 2 ≤ (reg st.data .r14).toNat ∧ 2 ≤ T) ∨
        (st'.pc = Host.addrOf (k + 1356) ∧ ((reg st.data .r14).toNat < 2 ∨ T = 1)))) st := by
  have hr0 : (hfEnv B it tb st.data).regions[0]? = some (B, 632) := rfl
  have hr2 : (hfEnv B it tb st.data).regions[2]? = some (it, 1) := rfl
  have hita : itaS.eval (hfEnv B it tb st.data) = it := he.symm
  have hT0 : 1 ≤ T := by
    obtain ⟨_, _, -, -, -, rfl, h1⟩ := ht
    exact h1
  refine (flag_run hk wFlagH (good := hfGood) (by decide +kernel) hwf hpc hsp hax he h0 ht hT).mono fun s h' => ?_
  obtain ⟨lf, hg, hm, hpc', c1, c2⟩ := h'
  simp only [hfGood, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨⟨⟨⟨hst, g1⟩, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩ := hg
  have hitw := ProverX64V3Clmul.Trace.wordAt_of_bytesAt
    (hm.bytesAt_write hr0 (show 8 + 8 ≤ 632 by decide) (ProverX64V3Clmul.Runtime.wroteAt_get g6))
  rw [hita] at hitw
  refine ⟨⟨hm.regs .rsp _ g1 |>.trans ?_, hm.regs .rbp _ g2,
    hm.regs .r14 _ g3, hm.df, fun q hq => hm.kept_ro hwf q hq,
    fun q hq => ?_, hitw, ?_⟩, ?_⟩
  · show (hfEnv B it tb st.data).base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq hr0]
    rfl
  · by_cases hin : InRange B 632 q
    · obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange (hwf.noWrap 0 B 632 hr0) hin
      have h := hm.mem 0 B 632 hr0 i hi
      unfold memByte at h
      rw [ProverX64V3Clmul.Runtime.keepsOff_none g5 hi fun ab hab => by
        obtain rfl := List.mem_singleton.mp hab
        intro hx
        refine hq (.inl ?_)
        have hx : 8 ≤ i ∧ i < 16 := hx
        exact ProverX64V3Clmul.DispKit.inRange_of_off hx.1 hx.2 (by omega)] at h
      exact h
    · refine ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf g4 fun r hr b sz hb hin' => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [hr0] at hb; cases hb; exact hin hin'
      · rw [hr2] at hb; cases hb; exact hq (.inr hin')
  · have h := hm.mem 2 it 1 hr2 0 (by decide)
    unfold memByte at h
    have hf := ProverX64V3Clmul.Runtime.wroteAt_get g7 0 (by decide)
    rw [Nat.add_zero] at hf
    rw [hf, show it + BitVec.ofNat 64 0 = it from BitVec.add_zero _] at h
    exact h.trans (congrArg some (show NativeRustcX64.Sym.byteOf (BitVec.ofNat 64 1) 0 = 1 by decide))
  · rcases hst with ⟨⟨h1, h2⟩, h3⟩ | ⟨h1, h2⟩
    · rw [h1] at hpc'
      exact .inl ⟨hpc', Nat.le_of_not_lt (of_decide_eq_false (c1 _ h2)), by
        have := of_decide_eq_false (c2 _ h3)
        have := hT0
        omega⟩
    · rw [h1] at hpc'
      exact .inr ⟨hpc', h2.imp (fun h2 => of_decide_eq_true (c1 _ h2)) fun h2 => of_decide_eq_true (c2 _ h2)⟩

end

end

#guard_axioms hand_setup
#guard_axioms flag_run
#guard_axioms hand_flag

end ProverX64V3Clmul.Ntt.Transform
