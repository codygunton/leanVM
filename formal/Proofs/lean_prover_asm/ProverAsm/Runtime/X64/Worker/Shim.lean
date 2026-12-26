module

public import ProverAsm.Runtime.X64.Worker.Hooks
public meta import ProverAsm.Runtime.X64.Worker.Frm
public import Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure1Shim
public meta import Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure1Shim
import all Kraken.X64.Semantics

/-!
# The pool worker's closure, up to its body

The closure's shim (at `240702` of the pinned assembly) copies the closure to its frame, runs its hooks (`Hooks`), and
calls the worker's body with the pool and the worker's number from the copy. `shim_run` ends at that call: the body does
not return.

Regions: `0` the frame, 176 bytes; `1` `SPAWN_HOOKS`; `2` (read only) the closure, 64 bytes.
-/

namespace ProverAsm.Runtime.Worker.Shim

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverAsm.Runtime.Hrk
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff)
open ProverX64V3Clmul.Pool.Closure0Closure1Shim (code jumpTargets)

@[expose] public section

/-- The worker's body, `__rust_begin_short_backtrace` of the pool's closure. -/
def mainLabel : Label :=
  "_RINvNtNtCs8ZKwes1zzDd_3std3sys9backtrace28___rust_begin_short_backtraceNCNCNvCsbEINLP2WzYj_8parallel4pool0s_0uEB1d_"

def pushed : List (Nat × Reg64) := [(128, .rbx), (136, .r12), (144, .r13), (152, .r14), (160, .r15), (168, .rbp)]

/-- The entry; the copies are aligned to 16 bytes. -/
def S0 : SState :=
  cutS [184, 16, 64] [(.rsp, .ptr 0 176), (.rdi, .ptr 2 0)] [] [] [2]
    [⟨2, 0, 8, .lit 0⟩, ⟨2, 16, 8, .lit 0⟩, ⟨2, 24, 8, .lit 0⟩]
    [alignFactAt 0 40 16, alignFactAt 0 24 16, alignFactAt 0 72 16]

/-- After the hooks. -/
def S24 : SState := cutS [184, 16, 64] [(.rsp, .ptr 0 8)] [] [] [2] []

/-- The copy's words that are read after the hooks: the pool, the worker's number. -/
def argW : List (Nat × Nat) := [(104, 8), (112, 8)]

end

set_option Elab.async false

sym_walk w0 := run code jumpTargets [] 0 S0
sym_walk w24 := run code jumpTargets [] 24 S24

public section

section
variable {X : Type} [Host] {rt : Runtime} {Pk : PthreadKeys} {H : Hand X} {I : OneThread X → OneThread X → Prop}
  {J : X → DataMem → Prop}
  {M0 M : BitVec 64 → Prop} {σ1 : RtState} {d1 : DataMem} {K : X → DataMem → Prop} {c : OneThread X}
  {N k kh kr kd ks : Nat} {tb p pool i : BitVec 64} {Post : OneThread X → Prop}

/-- **The closure's shim**, called with the closure at `p` in RDI: it reaches the worker's body with the pool in RDI and
the worker's number in RSI, having registered `SPAWN_HOOKS`' destructor. `N` is the stack left for the body. -/
theorem shim_run (hs : Setting rt Pk H I M0) (hK : Stable H J K) (h : Ok rt Pk H I M0 σ1 d1 M K c)
    (hp : NativeRustcX64.Placed code k)
    (hph : NativeRustcX64.Placed ProverX64V3Clmul.Pool.Closure0Closure1Closure0.code kh)
    (hpr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr)
    (hpd : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.SpawnHooksDrop.code kd)
    (hps : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.DropHookSlice.code ks)
    (hk : Stk M c.st.data (176 + (112 + (rt.budget + 56)))) (hN : Stk M c.st.data (176 + N))
    (hR : Ranges H M c.st.data (176 + (112 + (rt.budget + 56))) [(spawnHooksCell tb, 16)] [(p, 64)])
    (hslot : ∀ i < 8, H.ro (gotAddr "__cxa_thread_atexit_impl" + BitVec.ofNat 64 i))
    (hnz : (Kraken.label! "__cxa_thread_atexit_impl").toBitVec ≠ 0)
    (hti : ∀ q, InRange (addrOf spawnHooksTlsIndexLabel) 16 q → H.ro q)
    (htn : NoWrap (addrOf spawnHooksTlsIndexLabel) 16)
    (ht0 : WordAt d1 (addrOf spawnHooksTlsIndexLabel + 8#64) 8 0) (hdi : reg c.st.data .rdi = p)
    (hclo : Words c.st.data.dmem p [(0, 8), (16, 8), (24, 8)] zeros)
    (hpool : WordAt c.st.data.dmem (p + BitVec.ofNat 64 32) 8 pool.toNat)
    (hi : WordAt c.st.data.dmem (p + BitVec.ofNat 64 40) 8 i.toNat)
    (hal : WordAt c.st.data.dmem (spawnHooksCell tb) 8 0) (hone : WordAt c.st.data.dmem (spawnHooksCell tb + 8#64) 1 1)
    (hpc : c.st.pc = Host.addrOf (k + 0))
    (cont : ∀ c', Ok rt Pk H I M0 σ1 d1 M K c' → c'.st.pc = Kraken.label! mainLabel → reg c'.st.data .rdi = pool →
      reg c'.st.data .rsi = i → Stk M c'.st.data N → rspOf c'.st.data = rspOf c.st.data - BitVec.ofNat 64 176 →
      Words c'.st.data.dmem (spawnHooksCell tb) Hooks.cellW zeros →
      (∀ q, M q → ¬ scratch c.st.data (176 + (112 + (rt.budget + 56))) q → ¬ InWords [(spawnHooksCell tb, 16)] q →
        c'.st.data.dmem.get? q = c.st.data.dmem.get? q) → Runs rt Pk tb H I J Post c') :
    Runs rt Pk tb H I J Post c := by
  have hle := hk.le
  have htop := hk.top
  have hali := hk.align
  have hf := frame_toNat hk
  have hcell := List.mem_singleton_self (spawnHooksCell tb, 16)
  have hal' : ∀ o : Nat, o % 16 = 8 → o < 184 →
      (frameOf c.st.data 176 + BitVec.ofInt 64 (o : Int)).toNat % 16 = 0 := fun o ho ho' ↦ by
    rw [BitVec.ofInt_natCast, toNat_add_of_lt (by omega)]
    omega
  refine h.body hs hK hk hR hp (vars := fun _ ↦ 0) (j := 24) w0 (by decide +kernel) hpc
    (body_match rfl ⟨rfl, rfl, rfl, trivial⟩ ⟨frame_top.symm, hdi.trans (BitVec.add_zero _).symm, trivial⟩ trivial
      trivial ⟨hclo (0, 8) (by simp), hclo (16, 8) (by simp), hclo (24, 8) (by simp), trivial⟩
      ⟨align_fact (hal' 40 (by decide) (by decide)), align_fact (hal' 24 (by decide) (by decide)),
        align_fact (hal' 72 (by decide) (by decide)), trivial⟩) fun lf hlf s hh c1 h1 ha hv ↦ ?_
  obtain rfl := List.mem_singleton.mp hlf
  have hwf := body_wf (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + 24)).toBitVec) hs h hk hR
  have hF : Frm M 176 (112 + (rt.budget + 56)) [(spawnHooksCell tb, 16)] pushed c.st.data 0 c1.st.data :=
    .entry hk h hs hR hh.1 ha hv (by decide +kernel) (by decide +kernel)
  -- The copy's words.
  have copy : ∀ (o : Nat) (v : Sym) (x : BitVec 64), o + 8 ≤ 184 →
      (∀ i < 8, findWrite 0 (o + i) w0.S0.mem = some (v, i)) →
      v.eval (bodyEnv c.st.data 176 [(spawnHooksCell tb, 16)] [(p, 64)] (fun _ ↦ 0) (Host.addrOf (k + 24)).toBitVec
        c.st.data) = x → WordAt c1.st.data.dmem (frameOf c.st.data 176 + BitVec.ofNat 64 o) 8 x.toNat :=
    fun o v x ho hw hx ↦ by
      have := written hh.1 ha (r := 0) (o := o) (n := 8) (b := frameOf c.st.data 176) (sz := 184) rfl ho (v := v) hw
        (Nat.lt_of_lt_of_eq (BitVec.isLt _) (by decide)) fun i hi ↦ frame_own hk (by omega)
      rwa [hx] at this
  have c0 := copy 72 (.lit 0) 0#64 (by decide) (by decide +kernel) rfl
  have c16 := copy 88 (.lit 0) 0#64 (by decide) (by decide +kernel) rfl
  have c24 := copy 96 (.lit 0) 0#64 (by decide) (by decide +kernel) rfl
  have c32 := copy 104 (.load 2 32 8) pool (by decide) (by decide +kernel) (load_reg rfl hpool)
  have c40 := copy 112 (.load 2 40 8) i (by decide) (by decide +kernel) (load_reg rfl hi)
  have hal0 : Words c.st.data.dmem (spawnHooksCell tb) [(0, 8)] zeros := fun o ho ↦ by
    obtain rfl := List.mem_singleton.mp ho
    show WordAt _ (spawnHooksCell tb + 0#64) 8 0
    rw [BitVec.add_zero]
    exact hal
  have hone0 : Words c.st.data.dmem (spawnHooksCell tb) [(8, 1)] fun _ ↦ 1 := fun o ho ↦ by
    obtain rfl := List.mem_singleton.mp ho
    exact hone
  have hal1 := hv.words hh.1 hwf (r := 1) rfl (by decide +kernel) (by decide +kernel) (hR.own _ hcell) hal0 (0, 8)
    (by simp)
  have hone1 := hv.words hh.1 hwf (r := 1) rfl (by decide +kernel) (by decide +kernel) (hR.own _ hcell) hone0 (8, 1)
    (by simp)
  obtain ⟨hpc1, hret1⟩ := hF.callPc hk h1 ha hh.2.2
  have hk1 : Stk M c1.st.data (112 + (rt.budget + 56)) := by
    have := hk.call hF.rsp (by decide) (by decide)
    rwa [Nat.zero_add] at this
  -- The hooks' ranges: the copy's first 32 bytes, and `SPAWN_HOOKS`.
  have hr1 : (rspOf c1.st.data).toNat = (frameOf c.st.data 176).toNat := by
    rw [hF.rsp, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hn : (frameOf c.st.data 176 + BitVec.ofNat 64 72).toNat = (frameOf c.st.data 176).toNat + 72 :=
    toNat_add_of_lt (by omega)
  have hni : ∀ i < 32, (frameOf c.st.data 176 + BitVec.ofNat 64 72 + BitVec.ofNat 64 i).toNat =
      (frameOf c.st.data 176).toNat + (72 + i) := fun i hi ↦ by rw [addr_add, toNat_add_of_lt (by omega)]
  have hnw : NoWrap (frameOf c.st.data 176 + BitVec.ofNat 64 72) 32 := by unfold NoWrap; omega
  have hcw := hR.wrap (spawnHooksCell tb, 16) (List.mem_append_left _ hcell)
  have hR1 : Ranges H M c1.st.data (112 + (rt.budget + 56))
      (Hooks.ranges tb (frameOf c.st.data 176 + BitVec.ofNat 64 72)) [] := by
    refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩,
      fun _ h ↦ absurd h List.not_mem_nil, fun r hr ↦ ?_⟩
    · simp only [Hooks.ranges, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · intro i hi
        rw [addr_add]
        exact frame_own hk (by have : i < 32 := hi; omega)
      · exact hR.own _ hcell
    · simp only [Hooks.ranges, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · intro i hi hq
        have hi : i < 32 := hi
        rw [scratchRet_iff (by omega) (by omega), hni i hi] at hq
        omega
      · intro i hi hq
        refine hR.off _ hcell i hi ?_
        rw [scratchRet_iff (by omega) (by omega)] at hq
        rw [scratchRet_iff hle htop]
        omega
    · obtain rfl := List.mem_singleton.mp hr
      refine apart_of_off (show 0 < 32 by decide) hcw.2 hnw hcw.1 fun i hi hq ↦ ?_
      refine frame_ws hk hR (i := 72 + i) (by omega) ⟨_, hcell, ?_⟩
      rw [← addr_add]
      exact hq
    · simp only [Hooks.ranges, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨hnw, Nat.succ_pos 31⟩
      · exact hcw
  refine Hooks.hooks_run hs hK hph h1 hk1 hR1 hpr hpd hps hslot hnz hti htn ht0
    (ha.reg hh.1 (r := .rdi) (v := .ptr 0 72) rfl) (fun o ho ↦ ?_) ?_ hone1 (hpc1.trans (hph.label (j := 0) rfl))
    fun c2 h2 hd hcell2 ↦ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl <;> rw [addr_add]
    · exact c0
    · exact c16
    · exact c24
  · have : WordAt c1.st.data.dmem (spawnHooksCell tb + 0#64) 8 0 := hal1
    rwa [BitVec.add_zero] at this
  -- Back from the hooks.
  have hvs : ∀ q, InWords (Hooks.ranges tb (frameOf c.st.data 176 + BitVec.ofNat 64 72)) q →
      InWords [(spawnHooksCell tb, 16)] q ∨
        ((frameOf c.st.data 176).toNat ≤ q.toNat ∧ q.toNat < (frameOf c.st.data 176).toNat + 104) :=
      fun q ⟨r, hr, hq⟩ ↦ by
    simp only [Hooks.ranges, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · right
      obtain ⟨i, hi, rfl⟩ := inRange_off hq
      have hi : i < 32 := hi
      show _ ≤ (frameOf c.st.data 176 + BitVec.ofNat 64 72 + BitVec.ofNat 64 i).toNat ∧ _
      rw [hni i hi]
      omega
    · exact .inl ⟨_, hcell, hq⟩
  have hF2 := hF.back hk (Nat.le_refl _) hd (lo := 104) (by decide) (by decide) hvs fun i hi ↦ frame_ws hk hR hi
  have arg : ∀ (o : Nat) (x : BitVec 64), 104 ≤ o → o + 8 ≤ 184 →
      WordAt c1.st.data.dmem (frameOf c.st.data 176 + BitVec.ofNat 64 o) 8 x.toNat →
      WordAt c2.st.data.dmem (frameOf c.st.data 176 + BitVec.ofNat 64 o) 8 x.toNat := fun o x h3 h4 hw ↦
    hw.of_agree fun i hi ↦ by
      rw [addr_add]
      refine hd.same _ (frame_own hk (by omega)) (frame_off hk hF.rsp (Nat.zero_le _) (by omega) (by omega)) fun hq ↦ ?_
      rcases hvs _ hq with h5 | h5
      · exact frame_ws hk hR (by omega) h5
      · rw [toNat_add_of_lt (by omega)] at h5
        omega
  refine h2.body hs hK hk hR hp (vars := fun _ ↦ 0) (j := 27) w24 (by decide +kernel) (hd.pc.trans hret1)
    (body_match rfl ⟨rfl, rfl, rfl, trivial⟩ ⟨hF2.rsp, trivial⟩ trivial trivial trivial trivial)
    fun lf hlf s hh2 c3 h3 ha3 hv3 ↦ ?_
  obtain rfl := List.mem_singleton.mp hlf
  have hF3 := hF2.walk hk h2 hs hR (o' := 0) hh2.1 ha3 hv3 (by decide +kernel) (by decide +kernel)
  refine cont c3 h3 (hF3.callPc hk h3 ha3 hh2.2.2).1
    ((ha3.reg hh2.1 (r := .rdi) (v := .load 0 104 8) rfl).trans
      (load_reg rfl (arg 104 pool (by decide) (by decide) c32)))
    ((ha3.reg hh2.1 (r := .rsi) (v := .load 0 112 8) rfl).trans (load_reg rfl (arg 112 i (by decide) (by decide) c40)))
    ?_ (hF3.rsp.trans (BitVec.add_zero _)) (hv3.words hh2.1 (body_wf hs h2 hk hR) (r := 1) rfl (by decide +kernel)
      (by decide +kernel) (hR.own _ hcell) hcell2) hF3.same
  have := hN.call hF3.rsp (by decide) (by decide)
  rwa [Nat.zero_add] at this

end

end

end ProverAsm.Runtime.Worker.Shim
