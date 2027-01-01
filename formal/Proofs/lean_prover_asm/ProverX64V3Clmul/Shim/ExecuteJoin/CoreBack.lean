import ProverX64V3Clmul.Shim.ExecuteJoin.ToExecuteWith
import Elf.X64.Sym.Cfg.Got

/-!
# `cpu::execute::execute` after its call of `execute_with` (x86-64)

**`core_back`**: from that return the code frees the buffer of the lanes' `Vec`, if the `Vec` has one, and comes to its own return. `Freed` is what the free leaves, in the words of the runtime's contract.
-/

namespace ProverX64V3Clmul.Shim.ExecuteJoin

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.DispKit (BackFrom)
open ProverAsm.Model.End (HeapBlock fieldOf vecBlock)
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)
open ProverAsm.Runtime.Hrk (eq64 walk_run rets_ok wfRo_split load_word load_reg wordAt_self apart_of_off)

set_option Elab.async false

/-- After the call. Region `0`: the frame and the return address; region `1`: the GOT slot of `free`. -/
def backS : SState := init [56, 8] [(.rsp, .ptr 0 8)] [(gotLabel "free", 1)]

/-- After the free, or without one. -/
def endS : SState := init [56] [(.rsp, .ptr 0 8)]

sym_walk wBack := run ProverX64V3Clmul.Execute.ExecuteExecute.code ProverX64V3Clmul.Execute.ExecuteExecute.jumpTargets [12] 8 backS

sym_walk wEnd := run ProverX64V3Clmul.Execute.ExecuteExecute.code ProverX64V3Clmul.Execute.ExecuteExecute.jumpTargets [] 12 endS

/-- **What is left after a code freed the blocks `bs`**, from the memory `d` with the runtime at `σ` to `d'` at `σ'`. It wrote the stack `Stk` too. -/
structure Freed [Kraken.Labels] (rt : Runtime) (Stk : BitVec 64 → Prop) (bs : List HeapBlock) (σ σ' : RtState) (d d' : DataMem) : Prop where
  inv : rt.Inv σ' d'
  apart : LiveApart σ' d'
  got : GotSlots σ' d'
  threads : SameThreads σ σ'
  live : ∀ b ∈ σ'.live, b ∈ σ.live
  keeps : ∀ b ∈ σ.live, b ∈ σ'.live ∨ b ∈ bs
  own : ∀ q, σ'.own q → σ.own q ∨ (d.get? q).isNone ∨ ∃ b ∈ bs, InRange b.1 b.2 q
  same : SameOutside d d' fun q ↦ σ.own q ∨ Stk q ∨ (∃ b ∈ bs, InRange b.1 b.2 q) ∨ (d.get? q).isNone
  kept : ∀ q, (d.get? q).isSome → (d'.get? q).isSome ∨ σ.own q ∨ ∃ b ∈ bs, InRange b.1 b.2 q
  hole : ∀ q, InHole q → (d.get? q).isNone → (d'.get? q).isNone

theorem Freed.refl [Kraken.Labels] {rt : Runtime} {Stk : BitVec 64 → Prop} {σ : RtState} {d : DataMem} (h1 : rt.Inv σ d) (h2 : LiveApart σ d) (h3 : GotSlots σ d) : Freed rt Stk [] σ σ d d :=
  ⟨h1, h2, h3, ⟨rfl, rfl⟩, fun _ h ↦ h, fun _ h ↦ .inl h, fun _ h ↦ .inl h, fun _ _ ↦ rfl, fun _ h ↦ .inl h, fun _ _ h ↦ h⟩

/-- **A code wrote the stack first**: `d` to `d1`. -/
theorem Freed.after [Kraken.Labels] {rt : Runtime} {Stk Stk1 : BitVec 64 → Prop} {bs : List HeapBlock} {σ σ' : RtState} {d d1 d2 : DataMem} (h : Freed rt Stk1 bs σ σ' d1 d2) (hk : NativeRustcX64.Kept d d1) (hs : SameOutside d d1 Stk)
    (hsub : ∀ q, Stk1 q → Stk q) (hm : ∀ q, Stk q → (d.get? q).isSome) : Freed rt Stk bs σ σ' d d2 := by
  have back : ∀ q, (d1.get? q).isNone → (d.get? q).isNone := fun q hq ↦ Option.isNone_iff_eq_none.2 (Option.not_isSome_iff_eq_none.1 fun hx ↦ ProverAsm.Runtime.not_none_of_some (hk q hx) hq)
  refine ⟨h.inv, h.apart, h.got, h.threads, h.live, h.keeps, fun q hq ↦ (h.own q hq).imp_right (Or.imp_left (back q)), fun q hq ↦ ?_, fun q hq ↦ h.kept q (hk q hq), fun q hq hx ↦ h.hole q hq ?_⟩
  · rw [h.same q ?_, hs q fun hx ↦ hq (.inr (.inl hx))]
    rintro (hx | hx | hx | hx)
    · exact hq (.inl hx)
    · exact hq (.inr (.inl (hsub q hx)))
    · exact hq (.inr (.inr (.inl hx)))
    · exact hq (.inr (.inr (.inr (back q hx))))
  · rw [hs q fun hy ↦ ProverAsm.Runtime.not_none_of_some (hm q hy) hx]
    exact hx

/-- **A call of `free`** with a live block, at its entry `st`. -/
theorem free_freed [Host] {rt : Runtime} {S n : Nat} {σ : RtState} {st : MachineState} {p : BitVec 64} (hfree : FreeSpec rt S) (hpc : st.pc = Kraken.label! "free") (hpre : RtPre rt S σ st.data) (hr : CallRule st.data) (hdi : reg st.data .rdi = p)
    (hl : (p, n) ∈ σ.live) (hoff : ∀ q, InRange p n q → ¬ scratchRet st.data S q) :
    Eventually (step1 Host.exe) (fun st2 ↦ BackFrom st.data st2 ∧ st2.data.df = false ∧ (∀ r, calleeSaved r = true → reg st2.data r = reg st.data r) ∧ ∃ σ', Freed rt (scratch st.data S) [(p, n)] σ σ' st.data.dmem st2.data.dmem) st := by
  obtain ⟨b1, b2, b3, -⟩ := hpre.2.2.1.2.2 _ hl
  have hs1 : st = ⟨st.data, Kraken.label! "free"⟩ := by rw [← hpc]
  have hF := hfree σ n st.data ⟨⟨hpre, .inr (by rw [hdi]; exact ⟨hl, b1, b2, fun i hi ↦ hoff _ (inRange_add hi)⟩)⟩, hr⟩
  rw [← hs1] at hF
  refine hF.mono fun st2 ⟨p1, p2, ⟨σ', hpost, hhole⟩, p3⟩ ↦ ⟨⟨p1, p2⟩, p3, ?_⟩
  rw [hdi] at hpost
  obtain ⟨-, ⟨⟨r1, r2⟩, r3, r4, r5, r6, r7, r8⟩, r9⟩ := hpost.resolve_left fun h ↦ b3 h.1
  have toBs : ∀ {q}, InRange p n q → ∃ b ∈ [(p, n)], InRange b.1 b.2 q := fun hq ↦ ⟨_, List.mem_singleton_self _, hq⟩
  refine ⟨r1, σ', r3, r4, r7, r8, fun b hb ↦ List.mem_of_mem_erase (r9 ▸ hb), fun b hb ↦ ?_, fun q hq ↦ (r6 q hq).imp_right (Or.imp_right toBs), fun q hq ↦ r5 q fun h ↦ hq (h.imp_right (Or.imp_right (Or.imp_left toBs))), fun q hq ↦ ?_, hhole⟩
  · by_cases e : b = (p, n)
    · exact .inr (e ▸ List.mem_singleton_self _)
    · exact .inl (r9 ▸ (List.mem_erase_of_ne e).2 hb)
  · by_cases hx : σ.own q ∨ InRange p n q
    · exact .inr (hx.imp_right toBs)
    · exact .inl (r2 q hx hq)

section
variable [Host] {rt : Runtime} {S Te ke : Nat} {σ : RtState} {m2 : MachineData} {st : MachineState} {bs : List HeapBlock}

/-- The code's last three instructions. -/
private theorem core_end (hp : Placed ProverX64V3Clmul.Execute.ExecuteExecute.code ke) (h1 : 48 ≤ (rspOf m2).toNat) (h2 : (rspOf m2).toNat + 8 ≤ 2 ^ 64)
    (hpc : st.pc = Host.addrOf (ke + 12)) (hsp : rspOf st.data = rspOf m2 - 40#64) (hdf : st.data.df = false) (hmap : Mapped st.data.dmem (rspOf m2 - 48#64) 56)
    (hbx : ProverAsm.Runtime.WordAt st.data.dmem (rspOf m2 - 8#64) 8 (reg m2 .rbx).toNat) (hra : ProverAsm.Runtime.WordAt st.data.dmem (rspOf m2) 8 (retOf m2).toBitVec.toNat) :
    Eventually (step1 Host.exe) (fun out ↦ BackFrom m2 out ∧ out.data.df = false ∧ out.data.dmem = st.data.dmem ∧ reg out.data .rbx = reg m2 .rbx ∧
      ∀ r ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], reg out.data r = reg st.data r) st := by
  have hb : (rspOf m2 - 48#64).toNat = (rspOf m2).toNat - 48 := toNat_sub_of_le (S := 48) (by omega)
  let env : Env := Env.ofMachine st.data [(rspOf m2 - 48#64, 56)] (fun _ ↦ 0) 0
  have hwf : env.WFRo := wfRo_split [(rspOf m2 - 48#64, 56)] [] rfl rfl (fun r hr ↦ by
    simp only [List.append_nil, List.mem_singleton] at hr
    subst hr
    exact ⟨hmap, by show (rspOf m2 - 48#64).toNat + 56 ≤ 2 ^ 64; omega⟩) (List.pairwise_singleton _ _) nofun
  have hm0 : Match env endS st.data := match_ofMachine ⟨rfl, trivial⟩ ⟨hsp.trans (by show _ = rspOf m2 - 48#64 + 8#64; bv_omega), trivial⟩ (labels := []) trivial (bounds := []) trivial (aliases := []) trivial
  refine walk_run hp wEnd hwf (fun lf hlf ↦ ?_) hpc hm0 [] (fun lf hlf ↦ ?_) fun lf hlf out g hk hs ↦ ?_ <;> rw [List.mem_singleton] at hlf <;> subst hlf
  · trivial
  · heavy_decide
  obtain ⟨hm, -, hpc'⟩ := g
  refine .done _ ⟨⟨?_, ?_⟩, hm.df.trans hdf, ?_, ?_, fun r hr ↦ hm.regs r (.reg r) ((by heavy_decide : ∀ r ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], wEnd.S0.reg r = some (.reg r)) r hr)⟩
  · rw [show out.pc = _ from hpc', load_reg (env := env) (r := 0) (off := 48) (x := (retOf m2).toBitVec) (by show rspOf m2 - 48#64 + 48#64 = _; bv_omega) hra]
    exact Int64.ofBitVec_toBitVec _
  · exact (hm.regs .rsp (.ptr 0 56) (by heavy_decide)).trans (by show rspOf m2 - 48#64 + 56#64 = _; bv_omega)
  · refine Std.ExtHashMap.ext_getElem? fun q ↦ hs q ?_
    rintro ⟨_, hx, -⟩
    cases hx
  · exact (hm.regs .rbx (.load 0 40 8) (by heavy_decide)).trans (load_reg (env := env) (r := 0) (off := 40) (by show rspOf m2 - 48#64 + 40#64 = rspOf m2 - 8#64; bv_omega) hbx)

/-- **From `execute_with`'s return to the return of `cpu::execute::execute`**: `bs` is the block of the `Vec` at RSP + 8, or none. The premises on the state `st`: its stack is mapped and off the runtime and the block, the caller's RBX and the
return address are in the frame, the runtime is in order, and `free` has `Te` bytes of stack. -/
theorem core_back (hp : Placed ProverX64V3Clmul.Execute.ExecuteExecute.code ke) (hfree : FreeSpec rt Te) (hS : Te + 48 ≤ S) (h1 : S ≤ (rspOf m2).toNat) (h2 : (rspOf m2).toNat + 8 ≤ 2 ^ 64) (hal : (rspOf m2).toNat % 16 = 8)
    (hpc : st.pc = Host.addrOf (ke + 8)) (hsp : rspOf st.data = rspOf m2 - 40#64) (hdf : st.data.df = false)
    (hstk : ∀ q, scratchRet m2 S q → (st.data.dmem.get? q).isSome ∧ ¬ σ.own q) (hgo : GotOffStack m2 S)
    (hinv : rt.Inv σ st.data.dmem) (hla : LiveApart σ st.data.dmem) (hgs : GotSlots σ st.data.dmem)
    (hbx : ProverAsm.Runtime.WordAt st.data.dmem (rspOf m2 - 8#64) 8 (reg m2 .rbx).toNat) (hra : ProverAsm.Runtime.WordAt st.data.dmem (rspOf m2) 8 (retOf m2).toBitVec.toNat)
    (hbs : bs = vecBlock 200 (fieldOf st.data.dmem (rspOf m2 - 32#64) 0) (fieldOf st.data.dmem (rspOf m2 - 32#64) 1)) (hlive : ∀ b ∈ bs, b ∈ σ.live) (hoff : ∀ b ∈ bs, ∀ q, InRange b.1 b.2 q → ¬ scratchRet m2 S q) :
    Eventually (step1 Host.exe) (fun out ↦ BackFrom m2 out ∧ out.data.df = false ∧ reg out.data .rbx = reg m2 .rbx ∧ (∀ r ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], reg out.data r = reg st.data r) ∧
      ∃ σ', Freed rt (scratch m2 S) bs σ σ' st.data.dmem out.data.dmem) st := by
  have hb : (rspOf m2 - 48#64).toNat = (rspOf m2).toNat - 48 := toNat_sub_of_le (S := 48) (by omega)
  have hl : "free" ∈ runtimeSyms := by simp [runtimeSyms]
  obtain ⟨g1, g2, g3⟩ := hgs.1 _ hl
  have hmine : ∀ i < 56, scratchRet m2 S (rspOf m2 - 48#64 + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [scratchRet_iff h1 h2, toNat_add_of_lt (by omega)]
    omega
  have hmap : Mapped st.data.dmem (rspOf m2 - 48#64) 56 := fun i hi ↦ (hstk _ (hmine i hi)).1
  have hfw : NoWrap (rspOf m2 - 48#64) 56 := by show (rspOf m2 - 48#64).toNat + 56 ≤ 2 ^ 64; omega
  let env : Env := Env.ofMachine st.data [(rspOf m2 - 48#64, 56), (gotAddr "free", 8)] (fun _ ↦ 0) (Host.addrOf (ke + 12)).toBitVec
  have hwf : env.WFRo := wfRo_split [(rspOf m2 - 48#64, 56), (gotAddr "free", 8)] [] rfl rfl (fun r hr ↦ by
    simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨hmap, hfw⟩
    · exact ⟨g1.1, g2⟩) (.cons (fun o ho ↦ by
      obtain rfl := List.mem_singleton.1 ho
      refine apart_of_off (Nat.succ_pos _) (Nat.succ_pos _) hfw g2 fun i hi hin ↦ ?_
      obtain ⟨j, hj, e⟩ := range_offset hin
      exact hgo _ hl j hj (e ▸ hmine i hi)) (List.pairwise_singleton _ _)) nofun
  have hm0 : Match env backS st.data := match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hsp.trans (by show _ = rspOf m2 - 48#64 + 8#64; bv_omega), trivial⟩ (labels := [(gotLabel "free", 1)]) ⟨rfl, trivial⟩ (bounds := []) trivial (aliases := []) trivial
  have vcap : (Sym.load 0 16 8).eval env = BitVec.ofNat 64 (fieldOf st.data.dmem (rspOf m2 - 32#64) 0) :=
    load_word (env := env) (by show rspOf m2 - 48#64 + 16#64 = rspOf m2 - 32#64 + 0#64; bv_omega) (wordAt_self fun i hi ↦ by
      rw [show rspOf m2 - 32#64 + 0#64 + BitVec.ofNat 64 i = rspOf m2 - 48#64 + BitVec.ofNat 64 (16 + i) by bv_omega]
      exact hmap _ (by omega))
  have vptr : (Sym.load 0 24 8).eval env = BitVec.ofNat 64 (fieldOf st.data.dmem (rspOf m2 - 32#64) 1) :=
    load_word (env := env) (by show rspOf m2 - 48#64 + 24#64 = rspOf m2 - 32#64 + 8#64; bv_omega) (wordAt_self fun i hi ↦ by
      rw [show rspOf m2 - 32#64 + 8#64 + BitVec.ofNat 64 i = rspOf m2 - 48#64 + BitVec.ofNat 64 (24 + i) by bv_omega]
      exact hmap _ (by omega))
  have hcapl : fieldOf st.data.dmem (rspOf m2 - 32#64) 0 < 2 ^ 64 := Nat.lt_of_lt_of_eq (wordOf_lt_pow _ _ 8) (by decide)
  refine walk_run hp wBack hwf (rets_ok (j := 12) rfl rfl) hpc hm0 [(0, 0, 8)] (fun lf hlf ↦ ?_) fun lf hlf st1 g hk hs ↦ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl <;> heavy_decide
  have hk : NativeRustcX64.Kept st.data.dmem st1.data.dmem := hk
  have hsame : ∀ q, ¬ InRange (rspOf m2 - 48#64) 8 q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ hs q fun ⟨x, hx, b, sz, hb', h3, h4⟩ ↦ by
    rw [List.mem_singleton] at hx
    subst hx
    cases hb'
    refine hq ?_
    rw [Sym.inRange_iff (by omega)]
    simp only at h3 h4
    omega
  have hlow : ∀ q, InRange (rspOf m2 - 48#64) 8 q → scratch m2 S q := fun q hq ↦ by
    rw [Sym.inRange_iff (by omega)] at hq
    rw [scratch_iff h1]
    omega
  have up : ∀ q, scratch m2 S q → scratchRet m2 S q := fun q hq ↦ Nat.lt_of_lt_of_le hq (Nat.le_add_right _ _)
  have hbx1 : ProverAsm.Runtime.WordAt st1.data.dmem (rspOf m2 - 8#64) 8 (reg m2 .rbx).toNat := hbx.of_agree fun i hi ↦ hsame _ fun hx ↦ by
    rw [Sym.inRange_iff (by omega), toNat_add_of_lt (by rw [toNat_sub_of_le (S := 8) (by omega)]; omega), toNat_sub_of_le (S := 8) (by omega)] at hx
    omega
  have hra1 : ProverAsm.Runtime.WordAt st1.data.dmem (rspOf m2) 8 (retOf m2).toBitVec.toNat := hra.of_agree fun i hi ↦ hsame _ fun hx ↦ by
    rw [Sym.inRange_iff (by omega), toNat_add_of_lt (by omega)] at hx
    omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · -- no buffer
    obtain ⟨hm, hc, hpc1⟩ := g
    have hc0 : fieldOf st.data.dmem (rspOf m2 - 32#64) 0 = 0 := by
      have h := of_decide_eq_true (eq64.symm.trans hc.1)
      rw [vcap] at h
      have h := congrArg BitVec.toNat (show BitVec.ofNat 64 (fieldOf st.data.dmem (rspOf m2 - 32#64) 0) = 0#64 from h)
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcapl] at h
    have hnil : bs = [] := by rw [hbs, hc0]; rfl
    subst hnil
    have hregs : ∀ r ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], reg st1.data r = reg st.data r := fun r hr ↦ hm.regs r (.reg r) ((by heavy_decide : ∀ r ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], wBack.S0.reg r = some (.reg r)) r hr)
    have hd : st1.data.dmem = st.data.dmem := Std.ExtHashMap.ext_getElem? fun q ↦ hm.sameOutside_within hwf (lim := []) (by heavy_decide) q (by rintro ⟨_, hx, -⟩; cases hx)
    refine (core_end hp (by omega) h2 hpc1 ((hm.regs .rsp (.ptr 0 8) (by heavy_decide)).trans (by show rspOf m2 - 48#64 + 8#64 = _; bv_omega)) (hm.df.trans hdf) (fun i hi ↦ hk _ (hmap i hi)) hbx1 hra1).mono
      fun out ⟨e1, e2, e3, e4, e5⟩ ↦ ⟨e1, e2, e4, fun r hr ↦ (e5 r hr).trans (hregs r hr), σ, ?_⟩
    rw [e3, hd]
    exact .refl hinv hla hgs
  · -- the buffer is freed
    obtain ⟨hm, hc, hpc1, hret1⟩ := g
    have hc0 : fieldOf st.data.dmem (rspOf m2 - 32#64) 0 ≠ 0 := fun h0 ↦ by
      have h := of_decide_eq_false (eq64.symm.trans hc.1)
      rw [vcap, h0] at h
      exact h rfl
    generalize hcap : fieldOf st.data.dmem (rspOf m2 - 32#64) 0 = cap at *
    generalize hptr : fieldOf st.data.dmem (rspOf m2 - 32#64) 1 = ptr at *
    have hone : bs = [(BitVec.ofNat 64 ptr, 200 * cap)] := by rw [hbs]; exact ite_eq_right hc0
    have hbl := hlive (BitVec.ofNat 64 ptr, 200 * cap) (by rw [hone]; exact List.mem_singleton_self _)
    have hbo := hoff (BitVec.ofNat 64 ptr, 200 * cap) (by rw [hone]; exact List.mem_singleton_self _)
    obtain ⟨b1, b2, b3, -⟩ := hla.2.2 _ hbl
    have hregs : ∀ r ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], reg st1.data r = reg st.data r := fun r hr ↦ hm.regs r (.reg r) ((by heavy_decide : ∀ r ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], wBack.S1.reg r = some (.reg r)) r hr)
    have hsp1 : rspOf st1.data = rspOf m2 - 48#64 := (hm.regs .rsp (.ptr 0 0) (by heavy_decide)).trans (BitVec.add_zero _)
    have hdi1 : reg st1.data .rdi = BitVec.ofNat 64 ptr := (hm.regs .rdi (.load 0 24 8) (by heavy_decide)).trans vptr
    have hpcf : st1.pc = Kraken.label! "free" := by
      rw [hpc1, load_reg (env := env) (r := 1) (off := 0) (x := (Kraken.label! "free").toBitVec) (BitVec.add_zero _) g1]
      exact Int64.ofBitVec_toBitVec _
    have hdown : ∀ q, scratchRet st1.data Te q → scratchRet m2 S q := fun q hq ↦ by
      rw [scratchRet_iff (by rw [hsp1, hb]; omega) (by rw [hsp1, hb]; omega), hsp1, hb] at hq
      rw [scratchRet_iff h1 h2]
      omega
    have hown1 : ∀ q, σ.own q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ hsame q fun hx ↦ (hstk q (up q (hlow q hx))).2 hq
    have hpre : RtPre rt Te σ st1.data := by
      refine ⟨⟨by rw [hsp1, hb]; omega, by rw [hsp1, hb]; omega, fun i hi ↦ hk _ (hstk _ (hdown _ (inRange_add hi))).1⟩, rt.inv_frame _ _ _ hinv hown1, ProverX64V3Clmul.Runtime.LiveApart.of_kept hla hk, fun q hq ↦ (hstk q (hdown q hq)).2,
        ⟨fun l hl' ↦ ⟨(hgs.1 l hl').1.of_agree fun i hi ↦ hsame _ fun hx ↦ hgo l hl' i hi (up _ (hlow _ hx)), (hgs.1 l hl').2⟩, hgs.2⟩, fun l hl' i hi hx ↦ hgo l hl' i hi (hdown _ hx)⟩
    have hq56 : ∀ q, (rspOf m2).toNat - 40 ≤ q.toNat → q.toNat < (rspOf m2).toNat + 8 → scratchRet m2 S q := fun q h3 h4 ↦ by rw [scratchRet_iff h1 h2]; omega
    refine (free_freed hfree hpcf hpre ⟨by rw [hsp1, hb]; omega, hm.df.trans hdf⟩ hdi1 hbl fun q hq hx ↦ hbo q hq (hdown q hx)).bind fun st2 ⟨⟨p1, p2⟩, p3, r1, σ', hF⟩ ↦ ?_
    rw [← hone] at hF
    have hF0 : Freed rt (scratch m2 S) bs σ σ' st.data.dmem st2.data.dmem := hF.after hk (fun q hq ↦ hsame q fun hx ↦ hq (hlow q hx)) (fun q hq ↦ by
      rw [scratch_iff (by rw [hsp1, hb]; omega), hsp1, hb] at hq
      rw [scratch_iff h1]
      omega) fun q hq ↦ (hstk q (up q hq)).1
    -- the frame's last 16 bytes are as they were
    have hfr : ∀ q, (rspOf m2).toNat - 40 ≤ q.toNat → q.toNat < (rspOf m2).toNat + 8 → st2.data.dmem.get? q = st1.data.dmem.get? q := fun q h3 h4 ↦ by
      have hq := hq56 q h3 h4
      refine hF.same q ?_
      rintro (h | h | ⟨b, hb', h⟩ | h)
      · exact (hstk q hq).2 h
      · rw [scratch_iff (by rw [hsp1, hb]; omega), hsp1, hb] at h
        omega
      · exact hoff b hb' q h hq
      · exact ProverAsm.Runtime.not_none_of_some (hk q (hstk q hq).1) h
    have hmap2 : Mapped st2.data.dmem (rspOf m2 - 48#64) 56 := fun i hi ↦ by
      have hq := hmine i hi
      exact (hF0.kept _ (hmap i hi)).resolve_right fun h ↦ h.elim (hstk _ hq).2 fun ⟨b, hb', h⟩ ↦ hoff b hb' _ h hq
    have hregs2 : ∀ r ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], reg st2.data r = reg st1.data r := fun r hr ↦ r1 r ((by decide : ∀ r ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], calleeSaved r = true) r hr)
    refine (core_end hp (by omega) h2 (p1.trans hret1) (p2.trans (by rw [hsp1]; bv_omega)) p3 hmap2
      (hbx1.of_agree fun i hi ↦ hfr _ ?_ ?_) (hra1.of_agree fun i hi ↦ hfr _ ?_ ?_)).mono fun out ⟨e1, e2, e3, e4, e5⟩ ↦ ⟨e1, e2, e4, fun r hr ↦ (e5 r hr).trans ((hregs2 r hr).trans (hregs r hr)), σ', by rw [e3]; exact hF0⟩
    · rw [toNat_add_of_lt (by rw [toNat_sub_of_le (S := 8) (by omega)]; omega), toNat_sub_of_le (S := 8) (by omega)]; omega
    · rw [toNat_add_of_lt (by rw [toNat_sub_of_le (S := 8) (by omega)]; omega), toNat_sub_of_le (S := 8) (by omega)]; omega
    · rw [toNat_add_of_lt (by omega)]; omega
    · rw [toNat_add_of_lt (by omega)]; omega

end

end ProverX64V3Clmul.Shim.ExecuteJoin

#guard_axioms ProverX64V3Clmul.Shim.ExecuteJoin.core_back
