module

public import ProverX64V3Clmul.Runtime.Threads.Start.OnceWalksR
public import ProverX64V3Clmul.Runtime.Threads.Start.HeadCalls
import all ProverX64V3Clmul.Runtime.Threads.Start.OnceWalksR
import all ProverX64V3Clmul.Runtime.Threads.Start.OnceWalks
import all ProverX64V3Clmul.Runtime.Threads.Start.HeadWalks
import all ProverX64V3Clmul.Runtime.Threads.Start.Callees

/-!
# The segments of the `Once` path that keep the record's `Once` word (threads, a thread's start)

The walks of `Start/OnceWalksR.lean` as runs: `iHead3R_run`, `oHeadR_run`, `oJmpR_run`, `oLoopA_run`, `oLoopB_run`,
`oAfterA_run` and `oAfterB_run` write `initialize`'s or `Once::call`'s frame alone (`walkOkRo`: the word a read-only
region, refused a store); `cx_step` (the `lock cmpxchgl`, 30) and `xg_step` (the `xchgl`, 78) are one step each,
from the state a leaf leaves (`DrainWalk.oneStep_sound`), reading and writing the frame and the word. The facts at
`oLoopB`'s and `oAfterB`'s ends are `oLoop_run`'s and `oAfter_run`'s, in the environment of the state the piece
before the step started from.
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness (inRange_ofNat)

public section

section
variable [Host]

/-- **`walkOk` for the walk with the regions `ro` read-only** (`runRo`, `ro` holding `env`'s): its steps write only
the regions writable in `ro`, since the executor refuses a store to a read-only region. -/
theorem walkOkRo {Ok : Int64 → Prop} {C : Nat → Prop} {env : Env} {Rd Wr : BitVec 64 → Prop}
    {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} {k i : Nat} {S0 : SState} {ro : List Nat}
    {lv : List Leaf} (hp : Placed code k) (hw : runRo code jt cuts i S0 ro = some lv) (hwf : env.WFRo)
    (hsub : ∀ r ∈ env.roRegions, r ∈ ro)
    (hRd : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
      Rd (b + BitVec.ofNat 64 i))
    (hWr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → r ∉ ro → ∀ i < n,
      Wr (b + BitVec.ofNat 64 i))
    {u : MachineState} (hpc : u.pc = Host.addrOf (k + i)) (hm : Match env S0 u.data)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk env k) lv) {Q : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st, lf.Holds env k st →
      Eventually (fun s P ↦ step1Acc Rd Wr Host.exe s P ∧ Ok s.pc) Q st) lv)
    (hC : ∀ j, j ∉ cuts → C j) (hok : ∀ j, C j → j < code.length → Ok (Host.addrOf (k + j))) (hi : C i) :
    Eventually (fun s P ↦ step1Acc Rd Wr Host.exe s P ∧ Ok s.pc) Q u := by
  obtain ⟨lv', hw', rfl⟩ := Option.map_eq_some_iff.mp hw
  have hro : S0.roRegions = env.roRegions := hm.roRegions
  refine walkOk (env := { env with roRegions := ro }) hp hw' (hwf.withRo hsub) hRd hWr hpc hm.withRo
    (Cfg.allOf_of_forall fun lf hlf ↦ by
      have h := mem_of_allOf hret (List.mem_map_of_mem (f := Leaf.withRo S0.roRegions) hlf)
      exact h)
    (Cfg.allOf_of_forall fun lf hlf st h ↦ ?_) hC hok hi
  have h' := h.ofRo (env := env)
  rw [← hro] at h'
  exact mem_of_allOf cont (List.mem_map_of_mem hlf) st h'

end

end

namespace Once

@[expose] public section

/-- **A step of `Once::call` writing its frame alone**: it reads the frame and the `Once` word (`OIn`) and writes
only the frame's 112 bytes at `fb`, from a directive of the start's functions (`CodePc`). -/
abbrev OAccR [Host] (fb w : BitVec 64) (s : MachineState) (P : MachineState → Prop) : Prop :=
  step1Acc (OIn fb w) (InRange fb 112) Host.exe s P ∧ CodePc s.pc

end

public section

section
variable [Host] {k : Nat} {fb w : BitVec 64}

omit [Host] in
theorem envO_wr1 {u : MachineData} :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), (envO fb w u).regions[r]? = some (b, n) → r ∉ [1] → ∀ i < n,
      InRange fb 112 (b + BitVec.ofNat 64 i) := by
  intro r b n hb hr i hi
  match r, hb with
  | 0, hb => cases hb; exact inRange_ofNat hi (by decide)
  | 1, _ => exact absurd (List.mem_singleton_self 1) hr
  | _ + 2, hb => simp at hb

omit [Host] in
theorem envO_ro {u : MachineData} : ∀ r ∈ (envO fb w u).roRegions, r ∈ [1] := fun _ h ↦
  (List.not_mem_nil (show _ ∈ ([] : List Nat) from h)).elim

variable (hp : Placed ProverX64V3Clmul.Isa.OnceCall.code k) (hfn : NoWrap fb 112) (hwn : NoWrap w 4)
  (hap : Apart fb 112 w 4)
include hp hfn hwn hap

/-- **`owalk` with the `Once` word read only** (`runRo`): its steps write the frame alone. -/
theorem owalkR {jt : List (Nat × Nat)} {cuts : List Nat} {i : Nat} {S0 : SState} {lv : List Leaf}
    (hwk : runRo ProverX64V3Clmul.Isa.OnceCall.code jt cuts i S0 [1] = some lv) {u : MachineState}
    {d : MachineData} (hpc : u.pc = Host.addrOf (k + i)) (hf : Mapped d.dmem fb 112) (hw : Mapped d.dmem w 4)
    (hm : Match (envO fb w d) S0 u.data) (hret : AllOf (fun lf ↦ lf.stop.RetOk (envO fb w d) k) lv)
    {Q : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st, lf.Holds (envO fb w d) k st → Eventually (OAccR fb w) Q st) lv) :
    Eventually (OAccR fb w) Q u :=
  walkOkRo (C := fun _ ↦ True) hp hwk (envO_wf hf hfn hw hwn hap).toWFRo envO_ro envO_in envO_wr1 hpc hm hret cont
    (fun _ _ ↦ trivial) (fun _ _ hj ↦ codePc_of hp (by simp [startCodes]) hj) trivial

/-- **The prologue, the word kept** (`oHead_run` with the word read only). -/
theorem oHeadR_run {u : MachineState} (hu : OEntry k fb w u) :
    Eventually (OAccR fb w) (fun st ↦ OAt k fb w 14 st ∧ OSaved st.data.dmem fb u.data ∧
      frW st.data.dmem fb 24 = reg u.data .rsi ∧ frW st.data.dmem fb 16 = reg u.data .rdx ∧
      reg st.data .r12 = BitVec.ofNat 64 (wordOf u.data.dmem w 4) ∧ reg st.data .r13 = fb + 40#64 ∧
      reg st.data .r14 = reg u.data .r14 ∧ reg st.data .r15 = reg u.data .r15 ∧
      wordOf st.data.dmem w 4 = wordOf u.data.dmem w 4 ∧ st.data.df = u.data.df ∧
      frW st.data.dmem fb 104 = frW u.data.dmem fb 104) u :=
  owalkR hp hfn hwn hap oHeadR hu.pc hu.mapped hu.once
    (match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨by
      show rspOf u.data = fb + BitVec.ofInt 64 104
      rw [hu.rsp]; rfl, by
      show reg u.data .rdi = w + BitVec.ofInt 64 0
      rw [hu.rdi, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero], trivial⟩ trivial trivial trivial)
    ⟨trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ ⟨leaf_oat hfn hwn hap hu.mapped hu.once hs rfl rfl rfl hq,
      ⟨frW_reg hs (by omega) (by decide), frW_reg hs (by omega) (by decide), frW_reg hs (by omega) (by decide),
        frW_reg hs (by omega) (by decide), frW_reg hs (by omega) (by decide), frW_reg hs (by omega) (by decide)⟩,
      frW_reg hs (by omega) (by decide), frW_reg hs (by omega) (by decide),
      (hs.regs .r12 _ rfl).trans (once_evalO hu.once), (hs.regs .r13 _ rfl).trans rfl, hs.regs .r14 _ rfl,
      hs.regs .r15 _ rfl, by
        have := word_kept_at hs (r := 1) (o := 0) (m := 4) rfl (by omega) (by decide)
        simpa using this, hs.df, frW_kept hs (by omega) (by decide)⟩, trivial⟩

/-- **After the GOT loads, the word kept** (`oJmp_run` with the word read only). -/
theorem oJmpR_run {u : MachineState} (hu : OAt k fb w 16 u) {v : MachineData} (hsv : OSaved u.data.dmem fb v) :
    Eventually (OAccR fb w) (fun st ↦ OAt k fb w 20 st ∧ OSaved st.data.dmem fb v ∧
      (∀ r, r ≠ .rsp → r ≠ .rbp → r ≠ .rbx → reg st.data r = reg u.data r) ∧
      wordOf st.data.dmem w 4 = wordOf u.data.dmem w 4 ∧
      frW st.data.dmem fb 16 = frW u.data.dmem fb 16 ∧ frW st.data.dmem fb 24 = frW u.data.dmem fb 24 ∧
      st.data.df = u.data.df ∧ frW st.data.dmem fb 104 = frW u.data.dmem fb 104) u :=
  owalkR hp hfn hwn hap oJmpR hu.pc hu.mapped hu.once (oFr_match hu.rsp hu.rbp hu.rbx) ⟨trivial, trivial⟩
    ⟨fun st ⟨hs, _, hq⟩ ↦ .done _ ⟨leaf_oat hfn hwn hap hu.mapped hu.once hs rfl rfl rfl hq,
      osaved_kept hs hsv (by decide), fun r h1 h2 h3 ↦ by
        cases r <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | exact oReg hs rfl,
      by simpa using word_kept_at hs (r := 1) (o := 0) (m := 4) rfl (by omega) (by decide),
      frW_kept hs (by omega) (by decide), frW_kept hs (by omega) (by decide), hs.df,
      frW_kept hs (by omega) (by decide)⟩, trivial⟩

omit hp hfn hwn hap in
/-- `oFr3` describes a thread at the state's loop, R12 and the word `3`. -/
theorem oFr3_match {u : MachineData} (h : rspOf u = fb) (hb : reg u .rbp = fb + 96#64) (hx : reg u .rbx = w)
    (h12 : reg u .r12 = 3#64) (h3 : WordAt u.dmem w 4 3) : Match (envO fb w u) oFr3 u := by
  have h0 : Match (envO fb w u)
      (init [112, 4] [(.rsp, .ptr 0 0), (.rbp, .ptr 0 96), (.rbx, .ptr 1 0), (.r12, .lit 3)]) u :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨by
      show rspOf u = fb + BitVec.ofInt 64 0
      rw [h, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero], by
      show reg u .rbp = fb + BitVec.ofInt 64 96
      rw [hb]; rfl, by
      show reg u .rbx = w + BitVec.ofInt 64 0
      rw [hx, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero], h12, trivial⟩ trivial trivial trivial
  exact h0.withKnownBytes (ProverAsm.Runtime.X64.PoolInit.known_word (env := envO fb w u) (r := 1) (o := 0) (x := 3)
    (show WordAt u.dmem (w + BitVec.ofNat 64 0) 4 3 by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact h3)
    (by decide) rfl)

/-- **The state's loop to the `lock cmpxchgl`, the word kept** (20 → 30, R12 and the word `3`): the state
`oLoopA`'s leaf describes, in the environment of the loop's state. -/
theorem oLoopA_run {u : MachineState} (hu : OAt k fb w 20 u) (h12 : reg u.data .r12 = 3#64)
    (h3 : WordAt u.data.dmem w 4 3) :
    Eventually (OAccR fb w) (fun st ↦ st.pc = Host.addrOf (k + 30) ∧ Match (envO fb w u.data) oLoopA.S0 st.data)
      u :=
  owalkR hp hfn hwn hap oLoopA hu.pc hu.mapped hu.once (oFr3_match hu.rsp hu.rbp hu.rbx h12 h3) ⟨trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ ⟨hq, hs⟩, trivial⟩

omit hfn hwn hap in
/-- **The `lock cmpxchgl`** (30), one step from `oLoopA`'s leaf to `cxS` (the word `1`, ZF set), reading and writing
the frame and the word. -/
theorem cx_step {d : MachineData} (hwf : (envO fb w d).WFRo) {m : MachineData}
    (hm : Match (envO fb w d) oLoopA.S0 m) :
    step1Acc (OIn fb w) (OIn fb w) Host.exe ⟨m, Host.addrOf (k + 30)⟩
      (fun st ↦ Match (envO fb w d) cxS st.data ∧ st.pc = Host.addrOf (k + 30 + 1)) :=
  Kraken.Effects.AllAcc.mono (Env.rd_sub envO_in) (Env.wr_sub fun r b n h _ ↦ envO_in r b n h)
    (DrainWalk.oneStep_sound hp cx_one hwf hm)

/-- **From the `lock cmpxchgl` to the closure's call, the word kept** (31 → 76; the facts of `oLoop_run`, in the
environment of the loop's state `d`, R12 `3` there). -/
theorem oLoopB_run {d : MachineData} (hf : Mapped d.dmem fb 112) (hw : Mapped d.dmem w 4)
    (h12 : reg d .r12 = 3#64) {v : MachineData} (hsv : OSaved d.dmem fb v) {u : MachineState}
    (hpc : u.pc = Host.addrOf (k + 31)) (hm : Match (envO fb w d) cxS u.data) :
    Eventually (OAccR fb w) (fun st ↦ OAt k fb w 76 st ∧ WordAt st.data.dmem w 4 1 ∧
      reg st.data .rsi = fb + 32#64 ∧ reg st.data .rdi = frW d.dmem fb 24 ∧
      reg st.data .rax = frW d.dmem fb 16 ∧ WordAt st.data.dmem (fb + 32#64) 4 0 ∧
      WordAt st.data.dmem (fb + 36#64) 1 0 ∧ OSaved st.data.dmem fb v ∧
      reg st.data .r12 = reg d .r12 ∧ reg st.data .r13 = reg d .r13 ∧
      reg st.data .r14 = reg d .r14 ∧ reg st.data .r15 = reg d .r15 ∧ st.data.df = d.df ∧
      frW st.data.dmem fb 104 = frW d.dmem fb 104) u :=
  owalkR hp hfn hwn hap oLoopB hpc hf hw hm ⟨trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ ⟨leaf_oat (u := ⟨d, 0⟩) hfn hwn hap hf hw hs rfl rfl rfl hq,
      once_word hs (v := .lit 1) (by decide) rfl (by decide),
      (hs.regs .rsi _ rfl).trans rfl,
      (hs.regs .rdi _ rfl).trans (frame_evalO (o := 24) (m := 8) hf (by omega)),
      (hs.regs .rax _ rfl).trans (frame_evalO (o := 16) (m := 8) hf (by omega)),
      word_val_at hs (r := 0) (o := 32) (m := 4) (v := .lit 0) rfl (by omega) (by decide) (by decide) rfl
        (by decide),
      word_val_at hs (r := 0) (o := 36) (m := 1) (v := .lit 0) rfl (by omega) (by decide) (by decide) rfl
        (by decide),
      osaved_kept hs hsv (by decide), (hs.regs .r12 _ rfl).trans h12.symm, hs.regs .r13 _ rfl,
      hs.regs .r14 _ rfl, hs.regs .r15 _ rfl, hs.df, frW_kept hs (by omega) (by decide)⟩, trivial⟩

omit hp hfn hwn hap in
/-- `oFr77` describes a thread after the closure returns: the `OnceState` word `0`, the `Once` word `1`. -/
theorem oFr77_match {u : MachineData} (h : rspOf u = fb) (hb : reg u .rbp = fb + 96#64) (hx : reg u .rbx = w)
    (h0 : WordAt u.dmem (fb + 32#64) 4 0) (h1 : WordAt u.dmem w 4 1) : Match (envO fb w u) oFr77 u :=
  ((oFr_match h hb hx).withKnownBytes
    (ProverAsm.Runtime.X64.PoolInit.known_word (env := envO fb w u) (r := 0) (o := 32) (x := 0) h0 (by decide)
      rfl)).withKnownBytes
    (ProverAsm.Runtime.X64.PoolInit.known_word (env := envO fb w u) (r := 1) (o := 0) (x := 1)
      (show WordAt u.dmem (w + BitVec.ofNat 64 0) 4 1 by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact h1)
      (by decide) rfl)

/-- **After the closure, to the `xchgl`, the word kept** (77 → 78): the state `oAfterA`'s leaf describes. -/
theorem oAfterA_run {u : MachineState} (hu : OAt k fb w 77 u) (h0 : WordAt u.data.dmem (fb + 32#64) 4 0)
    (h1 : WordAt u.data.dmem w 4 1) :
    Eventually (OAccR fb w) (fun st ↦ st.pc = Host.addrOf (k + 78) ∧ Match (envO fb w u.data) oAfterA.S0 st.data)
      u :=
  owalkR hp hfn hwn hap oAfterA hu.pc hu.mapped hu.once (oFr77_match hu.rsp hu.rbp hu.rbx h0 h1) ⟨trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ ⟨hq, hs⟩, trivial⟩

omit hfn hwn hap in
/-- **The `xchgl`** (78), one step from `oAfterA`'s leaf to `xgS` (the word `0`, EAX its old value `1`). -/
theorem xg_step {d : MachineData} (hwf : (envO fb w d).WFRo) {m : MachineData}
    (hm : Match (envO fb w d) oAfterA.S0 m) :
    step1Acc (OIn fb w) (OIn fb w) Host.exe ⟨m, Host.addrOf (k + 78)⟩
      (fun st ↦ Match (envO fb w d) xgS st.data ∧ st.pc = Host.addrOf (k + 78 + 1)) :=
  Kraken.Effects.AllAcc.mono (Env.rd_sub envO_in) (Env.wr_sub fun r b n h _ ↦ envO_in r b n h)
    (DrainWalk.oneStep_sound hp xg_one hwf hm)

/-- **From the `xchgl` to the return, the word kept** (79 → 95; `oAfter_run`'s facts, in the environment `d` of the
state after the closure): no waiter's bit in the old value `1`, so no futex wake. -/
theorem oAfterB_run {d : MachineData} (hf : Mapped d.dmem fb 112) (hw : Mapped d.dmem w 4) {u : MachineState}
    (hpc : u.pc = Host.addrOf (k + 79)) (hm : Match (envO fb w d) xgS u.data) :
    Eventually (OAccR fb w) (fun st ↦ ORet k fb w d st ∧ WordAt st.data.dmem w 4 0 ∧ st.data.df = d.df ∧
      frW st.data.dmem fb 104 = frW d.dmem fb 104) u :=
  owalkR hp hfn hwn hap oAfterB hpc hf hw hm ⟨trivial, trivial⟩
    ⟨fun st ⟨hs, _, hq⟩ ↦ .done _ ⟨⟨hq, (hs.regs .rsp _ rfl).trans rfl,
        (hs.regs .rbx _ rfl).trans (frame_evalO hf (by omega)),
        (hs.regs .r12 _ rfl).trans (frame_evalO hf (by omega)),
        (hs.regs .r13 _ rfl).trans (frame_evalO hf (by omega)),
        (hs.regs .r14 _ rfl).trans (frame_evalO hf (by omega)),
        (hs.regs .r15 _ rfl).trans (frame_evalO hf (by omega)),
        (hs.regs .rbp _ rfl).trans (frame_evalO hf (by omega)),
        fun i hi ↦ hs.kept_ro (envO_wf hf hfn hw hwn hap).toWFRo _ (hf i hi),
        fun i hi ↦ hs.kept_ro (envO_wf hf hfn hw hwn hap).toWFRo _ (hw i hi)⟩,
      once_word hs (v := .lit 0) (by decide) rfl (by decide), hs.df, frW_kept hs (by omega) (by decide)⟩, trivial⟩

end

end

end Once

public section

section
variable [Host] {k : Nat}

/-- **`initialize` to its call of `Once::call`, the word kept** (`iHead3_run` with the word read only): its steps
write the frame alone. -/
theorem iHead3R_run (hp : Placed ProverX64V3Clmul.Std.GetOrInitClosure0.code k) {fb w : BitVec 64}
    (hnw : NoWrap fb 48) (hwn : NoWrap w 4) (hap : Apart fb 48 w 4) {u : MachineState}
    (hpc : u.pc = Host.addrOf (k + 0)) (hrsp : rspOf u.data = fb + 40#64) (hrdi : reg u.data .rdi + 8#64 = w)
    (hf : Mapped u.data.dmem fb 48) (h3 : WordAt u.data.dmem w 4 3) :
    Eventually (fun s P ↦ step1Acc (IIn fb w) (InRange fb 48) Host.exe s P ∧ CodePc s.pc) (fun st ↦
      st.pc = Host.addrOf (k + 16) ∧ rspOf st.data = fb ∧ reg st.data .rdi = w ∧
      reg st.data .rsi = fb + BitVec.ofNat 64 8 ∧ reg st.data .rdx = (Kraken.label! handleVtableLabel).toBitVec ∧
      (∀ r, r ≠ .rsp → r ≠ .rdi → r ≠ .rsi → r ≠ .rdx → r ≠ .rax → r ≠ .rcx → reg st.data r = reg u.data r) ∧
      st.data.df = u.data.df ∧
      WordAt st.data.dmem (fb + BitVec.ofNat 64 8) 8 (fb + BitVec.ofNat 64 16).toNat ∧
      WordAt st.data.dmem (fb + BitVec.ofNat 64 16) 8 (reg u.data .rsi).toNat ∧
      WordAt st.data.dmem (fb + BitVec.ofNat 64 24) 8 (reg u.data .rdi).toNat ∧
      WordAt st.data.dmem w 4 3 ∧ Mapped st.data.dmem fb 48 ∧ FrKept fb 40 8 u.data st.data) u := by
  have hw : Mapped u.data.dmem w 4 := h3.1
  have hwf : (envI fb w u.data).WF := Env.wf_of ⟨⟨hf, hnw⟩, ⟨hw, hwn⟩, trivial⟩ (List.pairwise_pair.mpr hap)
  have hin : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (envI fb w u.data).regions[r]? = some (b, n) → ∀ i < n,
      IIn fb w (b + BitVec.ofNat 64 i) := by
    intro r b n hb i hi
    match r, hb with
    | 0, hb => cases hb; exact .inl (inRange_ofNat hi (by decide))
    | 1, hb => cases hb; exact .inr (inRange_ofNat hi (by decide))
    | _ + 2, hb => simp at hb
  have hwr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (envI fb w u.data).regions[r]? = some (b, n) → r ∉ [1] →
      ∀ i < n, InRange fb 48 (b + BitVec.ofNat 64 i) := by
    intro r b n hb hr i hi
    match r, hb with
    | 0, hb => cases hb; exact inRange_ofNat hi (by decide)
    | 1, _ => exact absurd (List.mem_singleton_self 1) hr
    | _ + 2, hb => simp at hb
  have h8 : (8#64 : BitVec 64) + BitVec.ofInt 64 (-8) = 0#64 := by decide
  have hm0 : Match (envI fb w u.data) Callees.iEntry u.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨by
      show rspOf u.data = fb + BitVec.ofInt 64 40
      rw [hrsp]; rfl, by
      show reg u.data .rdi = w + BitVec.ofInt 64 (-8)
      rw [← hrdi, BitVec.add_assoc, h8, BitVec.add_zero], trivial⟩ trivial trivial trivial
  have hm : Match (envI fb w u.data) iEntry3 u.data := hm0.withKnownBytes
    (ProverAsm.Runtime.X64.PoolInit.known_word (x := 3) (show WordAt u.data.dmem (w + 0#64) 4 3 by
      rw [BitVec.add_zero]; exact h3) (by decide) rfl)
  have hptr : ∀ o : Nat, (Sym.ptr 0 (o : Int)).eval (envI fb w u.data) = fb + BitVec.ofNat 64 o := fun o ↦ by
    show fb + BitVec.ofInt 64 (o : Int) = _
    rw [BitVec.ofInt_natCast]
  refine walkOkRo (C := (· ∉ Callees.iCuts)) hp Once.iHead3R hwf.toWFRo
    (fun _ h ↦ (List.not_mem_nil (show _ ∈ ([] : List Nat) from h)).elim) hin hwr hpc hm
    ⟨trivial, trivial⟩ ⟨fun st ⟨hs, _, hq⟩ ↦ .done _ ⟨hq, ?_, ?_, (hs.regs .rsi _ rfl).trans (hptr 8),
      (hs.regs .rdx _ rfl).trans rfl,
      fun r h1 h2 h3 h4 h5 h6 ↦ hs.regs r (.reg r) (by
        cases r <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 |
          exact absurd rfl h4 | exact absurd rfl h5 | exact absurd rfl h6),
      hs.df, ?_, word_sym_at hs (r := 0) (a := fb) rfl (o := 16) (by omega) (v := .reg .rsi) (by decide), ?_,
      ?_,
      fun i hi ↦ hs.kept_ro hwf.toWFRo _ (hf i hi),
      bytes_kept_at hs (r := 0) rfl (o := 40) (m := 8) (by omega) (by decide)⟩, trivial⟩ (fun _ h ↦ h)
    (fun _ _ hj ↦ codePc_of hp (by simp [startCodes]) hj) (by decide)
  · exact (hs.regs .rsp _ rfl).trans ((hptr 0).trans (by rw [BitVec.add_zero]))
  · exact (hs.regs .rdi _ rfl).trans (by
      show w + BitVec.ofInt 64 0 = w
      rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero])
  · have h := word_sym_at hs (r := 0) (a := fb) rfl (o := 8) (by omega) (v := .ptr 0 16) (by decide)
    rwa [show (Sym.ptr 0 16).eval (envI fb w u.data) = fb + BitVec.ofNat 64 16 from hptr 16] at h
  · have h := word_sym_at hs (r := 0) (a := fb) rfl (o := 24) (by omega) (v := .ptr 1 (-8)) (by decide)
    rwa [show (Sym.ptr 1 (-8)).eval (envI fb w u.data) = reg u.data .rdi by
      show w + BitVec.ofInt 64 (-8) = _
      rw [← hrdi, BitVec.add_assoc, h8, BitVec.add_zero]] at h
  · have h := word_kept_at hs (r := 1) (o := 0) (m := 4) rfl (by omega) (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
    exact ⟨fun i hi ↦ hs.kept_ro hwf.toWFRo _ (hw i hi), h.trans h3.2⟩

end

end

end ProverAsm.Threads.Start
