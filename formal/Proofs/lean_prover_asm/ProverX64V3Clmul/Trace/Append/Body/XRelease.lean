module

public import ProverX64V3Clmul.Trace.Append.Body.XWait
public import ProverX64V3Clmul.Trace.Append.Body.XWake
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Acc
public import ProverAsm.Heavy
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Trace.Append.Body.XWake
public meta import ProverX64V3Clmul.Trace.Append.States

/-!
# From the `XOR` table's wait to the dispatch lock's release (x86-64)

From the wait's `out` (`.LBB507_55`, block 62, `xor_quiet`'s `out`), with R13 the `Pool` `p`, RSP the frame `F`, RBP `0` (the
guard's "was panicking", `XWoken.rbp`) and the guard's word at `F + 24` the dispatch lock's address `p + 536` (`XGuard.guard`):

- `.LBB507_55`: `lock cmpxchgl` `1` into the result mutex at `p + 544` (from `0`), else `.LBB507_90` (`lock_contended`);
  `GLOBAL_PANIC_COUNT` tested, else `.LBB507_91` (`is_zero_slow_path`);
- `.LBB507_57`: its poison byte `p + 548` tested, else `.LBB507_92` (`unwrap_failed`, a stop);
- `.LBB507_58`: R15, RBX the panic payload `p + 552`, `p + 560`; `p + 552 := 0`; `GLOBAL_PANIC_COUNT` again, else `.LBB507_665`;
- `.LBB507_60`: `xchgl 0` into `p + 544` (the mutex released); `2` there (a waiter) goes to `.LBB507_93`'s futex wake, which the
  sequential walk rules out (the word is the `1` it wrote); RBP `0`, so `.LBB507_62`: `GLOBAL_PANIC_COUNT` again, else `.LBB507_667`;
- `.LBB507_63`: `xchgl 0` into the dispatch lock through the guard (`[F + 24] = p + 536`): released; `2` there goes to
  `.LBB507_94` (futex wake); R15 (the payload) `0` goes to `.LBB507_95`, the release's end; else `.LBB507_65` (directive 45),
  `resume_unwind`'s call: the panic raised again.

`xrel_run` proves this from `XOut`, carrying the exact writes (`XRelW`: `p + 536` 4 bytes `0`, `p + 544` 4 bytes `0`, `p + 552` 8
bytes `0`, nothing else). The other exits are cases, not claims.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- From the wait's `out` (`.LBB507_55`, block 62) to `resume_unwind`'s call (`.LBB507_65`, block 72). -/
def xrelSeg : List Directive :=
  b62 ++ (b63 ++ (b64 ++ (b65 ++ (b66 ++ (b67 ++ (b68 ++ (b69 ++ (b70 ++ (b71 ++ b72)))))))))

/-- At `out`: region 0 the guard's word at `F + 24` (RSP `F`, its `-24`), region 1 `GLOBAL_PANIC_COUNT`, both read only; region 2
the `Pool`'s 32 bytes from `p + 536` (R13 `p`, its `-536`), the dispatch lock to the payload; the guard's word their base. -/
def xrelS : SState := initRo [0, 1] [8, 8, 32] [(.rsp, .ptr 0 (-24)), (.r13, .ptr 2 (-536)), (.rbp, .lit 0)]
  [(globalPanicCountLabel, 1)] [] [(.load 0 0 8, 2, 0)]

end

set_option Elab.async false

sym_walk wXRel := run xrelSeg (jumpTable xrelSeg) [45] 0 xrelS

@[expose] public section

section
variable [Host]

/-- **At the wait's `out`**, for the `Pool` `p` and the frame `F`: RSP, R13, RBP, the direction flag; the frame's region, the
bytes it reads: the guard's word at `F + 24`, the `Pool`'s 32 bytes from `p + 536` and `GLOBAL_PANIC_COUNT`, data memory not
wrapping around, the `Pool`'s apart from both; the guard's word the dispatch lock's address. -/
structure XOut (k : Nat) (p F : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + b62Offset)
  rsp : reg st.data .rsp = F
  r13 : reg st.data .r13 = p
  rbp : reg st.data .rbp = 0
  df : st.data.df = false
  frameM : Mapped st.data.dmem (slot F 24) 8
  frameNw : NoWrap (slot F 24) 8
  gpcM : Mapped st.data.dmem (addrOf globalPanicCountLabel) 8
  gpcNw : NoWrap (addrOf globalPanicCountLabel) 8
  poolM : Mapped st.data.dmem (p + BitVec.ofNat 64 536) 32
  poolNw : NoWrap (p + BitVec.ofNat 64 536) 32
  apF : Apart (p + BitVec.ofNat 64 536) 32 (slot F 24) 8
  apG : Apart (p + BitVec.ofNat 64 536) 32 (addrOf globalPanicCountLabel) 8
  guard : WordAt st.data.dmem (slot F 24) 8 (p + BitVec.ofNat 64 536).toNat

/-- **The release's writes**, from `st0` to `d`: memory kept, changed only at the dispatch lock's word (`p + 536`), the result
mutex's (`p + 544`) and the payload's (`p + 552`), each now `0`; RSP, R13, the direction flag as at `out`. -/
structure XRelW (p F : BitVec 64) (d0 : DataMem) (d : MachineData) : Prop where
  kept : Kept d0 d.dmem
  same : SameOutside d0 d.dmem (fun q ↦ InRange (p + BitVec.ofNat 64 536) 4 q ∨ InRange (p + BitVec.ofNat 64 544) 4 q ∨
    InRange (p + BitVec.ofNat 64 552) 8 q)
  lock : WordAt d.dmem (p + BitVec.ofNat 64 536) 4 0
  mutex : WordAt d.dmem (p + BitVec.ofNat 64 544) 4 0
  payload : WordAt d.dmem (p + BitVec.ofNat 64 552) 8 0
  rsp : reg d .rsp = F
  r13 : reg d .r13 = p
  df : d.df = false

end

end

public section

theorem xrelSeg_placed [Host] {K : Nat} (hp : Placed code K) : Placed xrelSeg (K + b62Offset) :=
  Placed.infix hp (isInfixAt_append_of' b62_in_code b62_next (isInfixAt_append_of' b63_in_code b63_next
    (isInfixAt_append_of' b64_in_code b64_next (isInfixAt_append_of' b65_in_code b65_next
    (isInfixAt_append_of' b66_in_code b66_next (isInfixAt_append_of' b67_in_code b67_next
    (isInfixAt_append_of' b68_in_code b68_next (isInfixAt_append_of' b69_in_code b69_next
    (isInfixAt_append_of' b70_in_code b70_next (isInfixAt_append_of' b71_in_code b71_next b72_in_code))))))))))
    (append_ne_nil (ne_nil_of_length b62_length (by decide)))

/-- **The segment's labels**: `out` and the blocks' of the pinned assembly. -/
theorem xrel_labels : xrelSeg[0]? = some (.label ".LRowSetAppend_55") ∧ xrelSeg[10]? = some (.label ".LRowSetAppend_57") ∧
    xrelSeg[15]? = some (.label ".LRowSetAppend_58") ∧ xrelSeg[25]? = some (.label ".LRowSetAppend_60") ∧
    xrelSeg[32]? = some (.label ".LRowSetAppend_62") ∧ xrelSeg[37]? = some (.label ".LRowSetAppend_63") ∧
    xrelSeg[45]? = some (.label ".LRowSetAppend_65") := by
  decide +kernel

/-- `out` is block 62's first directive. -/
theorem xrel_out : b57Offset + 19 = b62Offset := rfl

/-- A write of `n` bytes of a value below `256 ^ n` leaves the word. -/
theorem wordAt_of_bytesAt_n' {d : DataMem} {a x : BitVec 64} {n : Nat}
    (h : BytesAt d a ((List.range n).map (Sym.byteOf x))) (hx : x.toNat < 256 ^ n) :
    WordAt d a n x.toNat := by
  refine wordAt_of_digits hx fun i hi ↦ ?_
  have := h i (by simp; exact hi)
  rw [this, List.getElem_map, List.getElem_range, Sym.byteOf, Nat.pow_mul]

section
variable [Host] {k : Nat} {p F : BitVec 64}

/-- **From the wait's `out` through the release** (x86-64): the dispatch lock released and no payload (`.LBB507_95`), or a
payload and `resume_unwind`'s call next (directive 45, `.LBB507_65`), both with the release's writes (`XRelW`); or one of the
other exits: the mutex contended (`.LBB507_90`), a panicking thread (`.LBB507_91`, `.LBB507_665`, `.LBB507_667`), the mutex
poisoned (`.LBB507_92`), a waiter on the dispatch lock (`.LBB507_94`). -/
theorem xrel_run (hp : Placed code k) {st : MachineState} (h : XOut k p F st) :
    Eventually (step1 Host.exe) (fun st' ↦
      (st'.pc = Kraken.label! ".LRowSetAppend_95" ∧ XRelW p F st.data.dmem st'.data) ∨
      (st'.pc = Host.addrOf (k + b62Offset + 45) ∧ XRelW p F st.data.dmem st'.data) ∨
      st'.pc = Kraken.label! ".LRowSetAppend_90" ∨ st'.pc = Kraken.label! ".LRowSetAppend_91" ∨
      st'.pc = Kraken.label! ".LRowSetAppend_92" ∨ st'.pc = Kraken.label! ".LRowSetAppend_665" ∨
      st'.pc = Kraken.label! ".LRowSetAppend_667" ∨ st'.pc = Kraken.label! ".LRowSetAppend_94") st := by
  have hs := xrelSeg_placed hp
  let env : Env := { Env.ofMachine st.data [(slot F 24, 8), (addrOf globalPanicCountLabel, 8), (p + BitVec.ofNat 64 536, 32)] with
    roRegions := [0, 1] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨h.frameM, h.frameNw⟩, ⟨h.gpcM, h.gpcNw⟩, ⟨h.poolM, h.poolNw⟩, trivial⟩ ?_
    intro r r' b b' n n' hr hne h1 h2
    have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
    have hr3' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    have hr2 : r = 2 := by
      rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with h0 | h0 | h0
      · subst h0; exact absurd List.mem_cons_self hr
      · subst h0; exact absurd (List.mem_cons_of_mem _ List.mem_cons_self) hr
      · exact h0
    subst hr2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1).symm
    rcases (show r' = 0 ∨ r' = 1 by omega) with rfl | rfl <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h2).symm
    · exact h.apF
    · exact h.apG
  have hb2 : env.regions[2]? = some (p + BitVec.ofNat 64 536, 32) := rfl
  have e24 : slot F 24 + BitVec.ofInt 64 (-24) = F := by
    unfold slot
    rw [BitVec.add_assoc, show BitVec.ofNat 64 24 + BitVec.ofInt 64 (-24) = 0#64 by decide, BitVec.add_zero]
  have e536 : p + BitVec.ofNat 64 536 + BitVec.ofInt 64 (-536) = p := by
    rw [BitVec.add_assoc, show BitVec.ofNat 64 536 + BitVec.ofInt 64 (-536) = 0#64 by decide, BitVec.add_zero]
  have hm0 : Match env xrelS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, ?_, trivial⟩ ⟨rfl, trivial⟩ trivial ⟨?_, trivial⟩
    · show reg st.data .rsp = slot F 24 + BitVec.ofInt 64 (-24)
      rw [h.rsp, e24]
    · show reg st.data .r13 = p + BitVec.ofNat 64 536 + BitVec.ofInt 64 (-536)
      rw [h.r13, e536]
    · exact h.rbp
    · have hg : WordAt env.mem0 (env.base 0 + BitVec.ofNat 64 0) 8 (p + BitVec.ofNat 64 536).toNat := by
        show WordAt st.data.dmem (slot F 24 + BitVec.ofNat 64 0) 8 _
        rw [add_ofNat_zero]
        exact h.guard
      show env.load 0 0 8 = p + BitVec.ofNat 64 536 + BitVec.ofInt 64 0
      rw [eval_load hg, BitVec.ofNat_toNat, BitVec.setWidth_eq, add_ofInt_zero]
  -- The release's writes, from a leaf's facts.
  have post : ∀ {S' : SState} {d : MachineData}, Match env S' d → writesIn [2] S' = true →
      keepsOff 2 32 [(0, 4), (8, 12), (16, 24)] S'.mem = true →
      wroteAt 2 0 4 (.lit 0) S'.mem = true → wroteAt 2 8 4 (.lit 0) S'.mem = true →
      wroteAt 2 16 8 (.lit 0) S'.mem = true →
      S'.reg .rsp = some (.ptr 0 (-24)) → S'.reg .r13 = some (.ptr 2 (-536)) → XRelW p F st.data.dmem d := by
    intro S' d hm hwi hko w536 w544 w552 hsp h13
    have wr : ∀ {o n : Nat}, o + n ≤ 32 → n ≤ 8 → wroteAt 2 o n (.lit 0) S'.mem = true →
        WordAt d.dmem (p + BitVec.ofNat 64 536 + BitVec.ofNat 64 o) n 0 := fun {o n} ho hn hw ↦ by
      have := wordAt_of_bytesAt_n' (hm.bytesAt_write hb2 ho (wroteAt_get hw)) (by
        show (BitVec.ofNat 64 0).toNat < 256 ^ n
        simp only [BitVec.toNat_ofNat, Nat.zero_mod]
        exact Nat.pow_pos (by decide))
      exact this
    have w0 := wr (by omega) (by omega) w536
    have w8 := wr (by omega) (by omega) w544
    have w16 := wr (by omega) (by omega) w552
    rw [add_ofNat_zero] at w0
    rw [add_ofNat_add_ofNat] at w8 w16
    refine ⟨hm.kept_ro hwf, fun q hq ↦ ?_, w0, w8, w16, (hm.regs .rsp _ hsp).trans e24, (hm.regs .r13 _ h13).trans e536,
      hm.df.trans h.df⟩
    simp only [not_or] at hq
    obtain ⟨q1, q2, q3⟩ := hq
    have hnw := h.poolNw
    by_cases hin : InRange (p + BitVec.ofNat 64 536) 32 q
    · have e := hm.mem 2 _ 32 hb2 _ hin
      unfold memByte at e
      have hi : (q - (p + BitVec.ofNat 64 536)).toNat < 32 := hin
      have hn : findWrite 2 (q - (p + BitVec.ofNat 64 536)).toNat S'.mem = none := keepsOff_none hko hi fun ab hab hab' ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
        unfold NoWrap at hnw
        rcases hab with rfl | rfl | rfl
        · exact q1 (by unfold InRange at hin ⊢; bv_omega)
        · exact q2 (by unfold InRange at hin ⊢; bv_omega)
        · exact q3 (by unfold InRange at hin ⊢; bv_omega)
      rw [hn, addr_of_sub'] at e
      exact e
    · exact get?_of_unwritten hm hwf (rs := [2]) hwi fun r hr b sz hb hin' ↦ by
        rw [List.mem_singleton] at hr
        subst hr
        rw [hb2] at hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        exact hin hin'
  have hpc0 : st.pc = Host.addrOf (k + b62Offset + 0) := h.pc.trans (by rw [Nat.add_zero])
  refine walk_then hs wXRel hwf ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ hpc0 hm0
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · rintro ⟨d, pc⟩ ⟨-, -, hpc'⟩
    exact .done _ (.inr (.inr (.inr (.inl hpc'))))
  · rintro ⟨d, pc⟩ ⟨-, -, hpc'⟩
    exact .done _ (.inr (.inr (.inr (.inr (.inl hpc')))))
  · rintro ⟨d, pc⟩ ⟨-, -, hpc'⟩
    exact .done _ (.inr (.inr (.inr (.inr (.inr (.inl hpc'))))))
  · rintro ⟨d, pc⟩ ⟨-, -, hpc'⟩
    exact .done _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl hpc')))))))
  · rintro ⟨d, pc⟩ ⟨-, -, hpc'⟩
    exact .done _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr hpc')))))))
  · rintro ⟨d, pc⟩ ⟨hm', -, hpc'⟩
    exact .done _ (.inl ⟨hpc', post hm' (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl⟩)
  · rintro ⟨d, pc⟩ ⟨hm', -, hpc'⟩
    exact .done _ (.inr (.inl ⟨hpc', post hm' (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl⟩))
  · rintro ⟨d, pc⟩ ⟨-, -, hpc'⟩
    exact .done _ (.inr (.inr (.inl hpc')))

end

end

@[expose] public section

/-- **The bytes the release tests**, at `out`. -/
structure XVals [Kraken.Labels] (p : BitVec 64) (d : DataMem) : Prop where
  lock : WordAt d (p + BitVec.ofNat 64 536) 4 1
  mutex : WordAt d (p + BitVec.ofNat 64 544) 5 0
  payload : WordAt d (p + BitVec.ofNat 64 552) 8 0
  gpc : WordAt d (addrOf globalPanicCountLabel) 8 0

end

public section

section
variable [Host] {k : Nat} {p F : BitVec 64}

/-- **The release with the bytes it tests known** (`XVals`): the dispatch lock `1`, the result mutex and its poison byte `0`, no
payload, `GLOBAL_PANIC_COUNT` `0`. Every side exit's test fails, so the release ends at `.LBB507_95` with its writes. -/
theorem xrel_sel (hp : Placed code k) {st : MachineState} (h : XOut k p F st) (hv : XVals p st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' ↦
      st'.pc = Kraken.label! ".LRowSetAppend_95" ∧ XRelW p F st.data.dmem st'.data) st := by
  have hs := xrelSeg_placed hp
  let env : Env := { Env.ofMachine st.data [(slot F 24, 8), (addrOf globalPanicCountLabel, 8), (p + BitVec.ofNat 64 536, 32)] with
    roRegions := [0, 1] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨h.frameM, h.frameNw⟩, ⟨h.gpcM, h.gpcNw⟩, ⟨h.poolM, h.poolNw⟩, trivial⟩ ?_
    intro r r' b b' n n' hr hne h1 h2
    have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
    have hr3' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    have hr2 : r = 2 := by
      rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with h0 | h0 | h0
      · subst h0; exact absurd List.mem_cons_self hr
      · subst h0; exact absurd (List.mem_cons_of_mem _ List.mem_cons_self) hr
      · exact h0
    subst hr2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1).symm
    rcases (show r' = 0 ∨ r' = 1 by omega) with rfl | rfl <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h2).symm
    · exact h.apF
    · exact h.apG
  have hb2 : env.regions[2]? = some (p + BitVec.ofNat 64 536, 32) := rfl
  have e24 : slot F 24 + BitVec.ofInt 64 (-24) = F := by
    unfold slot
    rw [BitVec.add_assoc, show BitVec.ofNat 64 24 + BitVec.ofInt 64 (-24) = 0#64 by decide, BitVec.add_zero]
  have e536 : p + BitVec.ofNat 64 536 + BitVec.ofInt 64 (-536) = p := by
    rw [BitVec.add_assoc, show BitVec.ofNat 64 536 + BitVec.ofInt 64 (-536) = 0#64 by decide, BitVec.add_zero]
  have hm0 : Match env xrelS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, ?_, trivial⟩ ⟨rfl, trivial⟩ trivial ⟨?_, trivial⟩
    · show reg st.data .rsp = slot F 24 + BitVec.ofInt 64 (-24)
      rw [h.rsp, e24]
    · show reg st.data .r13 = p + BitVec.ofNat 64 536 + BitVec.ofInt 64 (-536)
      rw [h.r13, e536]
    · exact h.rbp
    · have hg : WordAt env.mem0 (env.base 0 + BitVec.ofNat 64 0) 8 (p + BitVec.ofNat 64 536).toNat := by
        show WordAt st.data.dmem (slot F 24 + BitVec.ofNat 64 0) 8 _
        rw [add_ofNat_zero]
        exact h.guard
      show env.load 0 0 8 = p + BitVec.ofNat 64 536 + BitVec.ofInt 64 0
      rw [eval_load hg, BitVec.ofNat_toNat, BitVec.setWidth_eq, add_ofInt_zero]
  -- The release's writes, from a leaf's facts.
  have post : ∀ {S' : SState} {d : MachineData}, Match env S' d → writesIn [2] S' = true →
      keepsOff 2 32 [(0, 4), (8, 12), (16, 24)] S'.mem = true →
      wroteAt 2 0 4 (.lit 0) S'.mem = true → wroteAt 2 8 4 (.lit 0) S'.mem = true →
      wroteAt 2 16 8 (.lit 0) S'.mem = true →
      S'.reg .rsp = some (.ptr 0 (-24)) → S'.reg .r13 = some (.ptr 2 (-536)) → XRelW p F st.data.dmem d := by
    intro S' d hm hwi hko w536 w544 w552 hsp h13
    have wr : ∀ {o n : Nat}, o + n ≤ 32 → n ≤ 8 → wroteAt 2 o n (.lit 0) S'.mem = true →
        WordAt d.dmem (p + BitVec.ofNat 64 536 + BitVec.ofNat 64 o) n 0 := fun {o n} ho hn hw ↦ by
      have := wordAt_of_bytesAt_n' (hm.bytesAt_write hb2 ho (wroteAt_get hw)) (by
        show (BitVec.ofNat 64 0).toNat < 256 ^ n
        simp only [BitVec.toNat_ofNat, Nat.zero_mod]
        exact Nat.pow_pos (by decide))
      exact this
    have w0 := wr (by omega) (by omega) w536
    have w8 := wr (by omega) (by omega) w544
    have w16 := wr (by omega) (by omega) w552
    rw [add_ofNat_zero] at w0
    rw [add_ofNat_add_ofNat] at w8 w16
    refine ⟨hm.kept_ro hwf, fun q hq ↦ ?_, w0, w8, w16, (hm.regs .rsp _ hsp).trans e24, (hm.regs .r13 _ h13).trans e536,
      hm.df.trans h.df⟩
    simp only [not_or] at hq
    obtain ⟨q1, q2, q3⟩ := hq
    have hnw := h.poolNw
    by_cases hin : InRange (p + BitVec.ofNat 64 536) 32 q
    · have e := hm.mem 2 _ 32 hb2 _ hin
      unfold memByte at e
      have hi : (q - (p + BitVec.ofNat 64 536)).toNat < 32 := hin
      have hn : findWrite 2 (q - (p + BitVec.ofNat 64 536)).toNat S'.mem = none := keepsOff_none hko hi fun ab hab hab' ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
        unfold NoWrap at hnw
        rcases hab with rfl | rfl | rfl
        · exact q1 (by unfold InRange at hin ⊢; bv_omega)
        · exact q2 (by unfold InRange at hin ⊢; bv_omega)
        · exact q3 (by unfold InRange at hin ⊢; bv_omega)
      rw [hn, addr_of_sub'] at e
      exact e
    · exact get?_of_unwritten hm hwf (rs := [2]) hwi fun r hr b sz hb hin' ↦ by
        rw [List.mem_singleton] at hr
        subst hr
        rw [hb2] at hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        exact hin hin'
  -- The tested bytes' values in the walk's environment.
  have hb1 : env.base 1 = addrOf globalPanicCountLabel := rfl
  have hb2' : env.base 2 = p + BitVec.ofNat 64 536 := rfl
  have hG : env.load 1 0 8 = BitVec.ofNat 64 0 :=
    eval_load (by rw [hb1, add_ofNat_zero]; exact hv.gpc)
  have hL : env.load 2 0 4 = BitVec.ofNat 64 1 :=
    eval_load (by rw [hb2', add_ofNat_zero]; exact hv.lock)
  have hMu : env.load 2 8 4 = BitVec.ofNat 64 0 := eval_load (by
    have := WordAt.zero_sub hv.mutex (o := 0) (m := 4) (by omega)
    rw [add_ofNat_zero] at this
    rw [hb2', add_ofNat_add_ofNat]
    exact this)
  have hP : env.load 2 12 1 = BitVec.ofNat 64 0 := eval_load (by
    have := WordAt.zero_sub hv.mutex (o := 4) (m := 1) (by omega)
    rw [add_ofNat_add_ofNat] at this
    rw [hb2', add_ofNat_add_ofNat]
    exact this)
  have hY : env.load 2 16 8 = BitVec.ofNat 64 0 := eval_load (by
    rw [hb2', add_ofNat_add_ofNat]
    exact hv.payload)
  have hpc0 : st.pc = Host.addrOf (k + b62Offset + 0) := h.pc.trans (by rw [Nat.add_zero])
  refine walk_then hs wXRel hwf ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ hpc0 hm0
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · rintro ⟨d, pc⟩ ⟨-, ⟨hc1, -⟩, -⟩
    simp only [SBool.eval, Sym.eval, hG] at hc1
    exact absurd hc1 (by decide)
  · rintro ⟨d, pc⟩ ⟨-, ⟨hc1, -⟩, -⟩
    simp only [SBool.eval, Sym.eval, hP] at hc1
    exact absurd hc1 (by decide)
  · rintro ⟨d, pc⟩ ⟨-, ⟨hc1, -⟩, -⟩
    simp only [SBool.eval, Sym.eval, hG] at hc1
    exact absurd hc1 (by decide)
  · rintro ⟨d, pc⟩ ⟨-, ⟨hc1, -⟩, -⟩
    simp only [SBool.eval, Sym.eval, hG] at hc1
    exact absurd hc1 (by decide)
  · rintro ⟨d, pc⟩ ⟨-, ⟨hc1, -⟩, -⟩
    simp only [SBool.eval, Sym.eval, hL] at hc1
    exact absurd hc1 (by decide)
  · rintro ⟨d, pc⟩ ⟨hm', -, hpc'⟩
    exact .done _ ⟨hpc', post hm' (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl⟩
  · rintro ⟨d, pc⟩ ⟨-, ⟨hc1, -⟩, -⟩
    simp only [SBool.eval, Sym.eval, hY] at hc1
    exact absurd hc1 (by decide)
  · rintro ⟨d, pc⟩ ⟨-, ⟨hc1, -⟩, -⟩
    simp only [SBool.eval, Sym.eval, hMu] at hc1
    exact absurd hc1 (by decide)

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.xrel_labels
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.xrel_run
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.xrel_sel
