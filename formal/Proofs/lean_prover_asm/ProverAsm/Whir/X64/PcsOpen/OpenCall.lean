module

public import ProverAsm.Whir.X64.PcsOpen.ClaimsLast
import all ProverAsm.Whir.X64.PcsOpen.Edges
import ProverAsm.Contract.Commit.MerklePre

/-!
# `pcs::open`: the call of the opening

`OpenStart` is the state where `open_batch_mixed_whir_stacked` is called: the arguments in the registers and on the stack, the `WhirConfig` in the frame, and the heap with the claims, the configuration's two
buffers and the points. `open_call`: from the ladder's end the run comes there, or an allocation is refused.
-/

namespace ProverAsm.Whir.X64.PcsOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64 (usizeAt_of_wordAt)
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Contract.Whir ProverAsm.Contract.Whir.PcsOpen
open LeanVM.Parameters
open ProverX64V3Clmul.Whir.PcsOpen (code)

set_option Elab.async false

@[expose] public section

/-- The byte `o` above RSP at the opening's call. -/
def arg [Kraken.Labels] (m0 : MachineData) (o : Nat) : BitVec 64 := off (rspOf m0 - BitVec.ofNat 64 352) o

/-- **The state at the opening's call**: `c` the capacity of the two buffers of the configuration, `ps` the copied claims with the addresses of their points, without the out-of-domain claim, and `p` the address of its point. -/
structure OpenStart [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (a : PcsOpenArgs) (m0 : MachineData) (g : Nat → BitVec 64) (c : Nat) (ps : List (BitVec 64 × StackPoint)) (p : BitVec 64) (d : MachineData) : Prop where
  copied : Copied a m0 g c ps
  all : ps.length = a.rest.length
  point : p ≠ 0 ∧ p.toNat % 8 = 0
  heap : HeapAt rt S σ0 m0 [a.oodBlock m0.dmem] (copyBlocks a g c (ps ++ [(p, oodPoint a)])) (copyText a g (ps ++ [(p, oodPoint a)])) d
  rsp : rspOf d = rspOf m0 - BitVec.ofNat 64 352
  rdi : reg d .rdi = reg m0 .rdi
  rsi : reg d .rsi = BitVec.ofNat 64 a.μ
  rdx : reg d .rdx = a.stackVec
  rcx : reg d .rcx = a.committed
  r8 : reg d .r8 = arg m0 104
  r9 : reg d .r9 = g 45
  count : UsizeAt d.dmem (arg m0 8) (a.rest.length + 1)
  ring : UsizeAt d.dmem (arg m0 16) (reg m0 .r9).toNat
  rates : UsizeAt d.dmem (arg m0 104) c ∧ UsizeAt d.dmem (arg m0 112) (g 40).toNat ∧ UsizeAt d.dmem (arg m0 120) (Whir.ladderShape a.μ a.ρ).length
  folds : UsizeAt d.dmem (arg m0 128) c ∧ UsizeAt d.dmem (arg m0 136) (g 41).toNat ∧ UsizeAt d.dmem (arg m0 144) (Whir.ladderShape a.μ a.ρ).length
  queries : UsizeAt d.dmem (arg m0 152) (addrOf (slotOf a).1).toNat ∧ UsizeAt d.dmem (arg m0 160) (slotOf a).2.length
  saved : UsizeAt d.dmem (arg m0 304) (reg m0 .rbx).toNat ∧ UsizeAt d.dmem (arg m0 312) (reg m0 .r12).toNat ∧ UsizeAt d.dmem (arg m0 320) (reg m0 .r13).toNat ∧ UsizeAt d.dmem (arg m0 328) (reg m0 .r14).toNat ∧
    UsizeAt d.dmem (arg m0 336) (reg m0 .r15).toNat ∧ UsizeAt d.dmem (arg m0 344) (reg m0 .rbp).toNat
  ret : ∀ i < 8, d.dmem.get? (rspOf m0 + BitVec.ofNat 64 i) = m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 i)

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {a : PcsOpenArgs} {m0 : MachineData} {k Sg : Nat} {Stp : MachineState → Prop}

/-- **From directive 266 to the opening's call.** -/
theorem call_step266 (hp : NativeRustcX64.Placed code k) (hS2 : 352 ≤ S) (hE : Entry rt S σ0 a m0) (hn : a.rest.length < 512) {g : Nat → BitVec 64} {st : MachineState} (hA : AtC a m0 k c266 (Q266 rt S σ0 a m0) g st) :
    Eventually (step1 Host.exe) (fun st => st.pc = Kraken.label! openLabel ∧ ∃ g c ps p, OpenStart rt S σ0 a m0 g c ps p st.data) st := by
  have hS : 336 ≤ S := by omega
  obtain ⟨c, ps, hC, hl, hne, hal, hH⟩ := hA.p
  have hs := stk hE
  refine hA.walk hp w266 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hcd, hpc⟩ => .done _ ⟨hpc.1, g, c, ps, g 60, ?_⟩, trivial⟩
  have r0 : (c266.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 336, 344) := by
    show (c266.regions g)[0]? = _
    rw [Cut.regions_get]; exact congrArg (fun x => some (x, 344)) (base17 hA.fixed)
  have b0 : (c266.envAt k g st.data).base 0 = rspOf m0 - BitVec.ofNat 64 336 := Env.base_eq r0
  have e352 : rspOf m0 - BitVec.ofNat 64 336 + BitVec.ofInt 64 (-16) = rspOf m0 - BitVec.ofNat 64 352 := by
    rw [show (rspOf m0 - BitVec.ofNat 64 352) = rspOf m0 - BitVec.ofNat 64 336 - BitVec.ofNat 64 16 by rw [BitVec.sub_sub, ← BitVec.ofNat_add], BitVec.sub_eq_add_neg _ (BitVec.ofNat 64 16)]
    rfl
  have b6 : (c266.envAt k g st.data).base 6 = rspOf m0 - BitVec.ofNat 64 352 := by
    have h := hA.m.aliases (.ptr 0 (-16)) 6 0 rfl
    change (c266.envAt k g st.data).base 0 + BitVec.ofInt 64 (-16) = (c266.envAt k g st.data).base 6 + BitVec.ofInt 64 0 at h
    rw [b0, e352] at h
    exact (h.trans (BitVec.add_zero _)).symm
  have r6 : (c266.envAt k g st.data).regions[6]? = some (rspOf m0 - BitVec.ofNat 64 352, 16) := by
    have h : (c266.envAt k g st.data).regions[6]? = some (g 63, 16) := by show (c266.regions g)[6]? = _; rw [Cut.regions_get]; rfl
    rw [← b6, Env.base_eq h]; exact h
  have ea : ∀ o, rspOf m0 - BitVec.ofNat 64 336 + BitVec.ofNat 64 o = arg m0 (16 + o) := fun o => by
    have h16 : rspOf m0 - BitVec.ofNat 64 336 = rspOf m0 - BitVec.ofNat 64 352 + BitVec.ofNat 64 16 := by
      rw [show (rspOf m0 - BitVec.ofNat 64 352) = rspOf m0 - BitVec.ofNat 64 336 - BitVec.ofNat 64 16 by rw [BitVec.sub_sub, ← BitVec.ofNat_add], BitVec.sub_add_cancel]
    rw [h16, arg, off, BitVec.add_assoc, ← BitVec.ofNat_add]
  have fr : ∀ {o : Nat} {v : Sym} {n : Nat}, o + 8 ≤ 344 → found 0 o v w266.S0 = true → v.eval (c266.envAt k g st.data) = BitVec.ofNat 64 n → n < 2 ^ 64 → UsizeAt st1.data.dmem (arg m0 (16 + o)) n := fun ho hf hv hn => by
    have h := found_usize hm r0 ho hf
    rwa [ea, hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at h
  have vs : ∀ {x : BitVec 64}, x = BitVec.ofNat 64 x.toNat := fun {x} => by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hc := hC.lad.size
  have lim_st : ∀ q, InLim (c266.envAt k g st.data) [dF, (6, 0, 16)] q → scratchRet m0 S q := by
    rintro q ⟨x, hx, b, n, hb, h1, h2⟩
    have e1 := rsp_sub hE hS
    have e2 := rsp_sub hE hS2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · rw [r0] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      simp only at h1 h2
      exact (scr_iff hE).mpr (by omega)
    · rw [r6] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      simp only at h1 h2
      exact (scr_iff hE).mpr (by omega)
  refine
    { copied := hC, all := hl, point := ⟨hne, hal⟩
      heap := ?_
      rsp := (hm.regs .rsp _ rfl).trans (by show (c266.envAt k g st.data).base 0 + BitVec.ofInt 64 (-16) = _; rw [b0, e352])
      rdi := (hm.regs .rdi _ rfl).trans (hA.fixed.regs .rdi)
      rsi := (hm.regs .rsi _ rfl).trans hC.lad.mu
      rdx := (hm.regs .rdx _ rfl).trans ?_
      rcx := (hm.regs .rcx _ rfl).trans ?_
      r8 := (hm.regs .r8 _ rfl).trans (by show (c266.envAt k g st.data).base 0 + BitVec.ofInt 64 88 = _; rw [b0]; exact ea 88)
      r9 := hm.regs .r9 _ rfl
      count := ?_
      ring := fr (o := 0) (v := .var 9) (by decide) (by decide +kernel) ((hA.fixed.regs .r9).trans vs) (BitVec.isLt _)
      rates := ⟨fr (o := 88) (v := .var 43) (by decide) (by decide +kernel) hC.lad.caps.1 (by omega), fr (o := 96) (v := .var 40) (by decide) (by decide +kernel) vs (BitVec.isLt _), fr (o := 104) (v := .var 42) (by decide) (by decide +kernel) hC.lad.len (by omega)⟩
      folds := ⟨fr (o := 112) (v := .var 44) (by decide) (by decide +kernel) hC.lad.caps.2 (by omega), fr (o := 120) (v := .var 41) (by decide) (by decide +kernel) vs (BitVec.isLt _), fr (o := 128) (v := .var 42) (by decide) (by decide +kernel) hC.lad.len (by omega)⟩
      queries := ⟨fr (o := 136) (v := .var 23) (by decide) (by decide +kernel) (hC.lad.arr.trans vs) (BitVec.isLt _), fr (o := 144) (v := .var 24) (by decide) (by decide +kernel) hC.lad.cnt ?_⟩
      saved := ⟨fr (o := 288) (v := .var 1) (by decide) (by decide +kernel) ((hA.fixed.regs .rbx).trans vs) (BitVec.isLt _), fr (o := 296) (v := .var 12) (by decide) (by decide +kernel) ((hA.fixed.regs .r12).trans vs) (BitVec.isLt _), fr (o := 304) (v := .var 13) (by decide) (by decide +kernel) ((hA.fixed.regs .r13).trans vs) (BitVec.isLt _), fr (o := 312) (v := .var 14) (by decide) (by decide +kernel) ((hA.fixed.regs .r14).trans vs) (BitVec.isLt _), fr (o := 320) (v := .var 15) (by decide) (by decide +kernel) ((hA.fixed.regs .r15).trans vs) (BitVec.isLt _), fr (o := 328) (v := .var 7) (by decide) (by decide +kernel) ((hA.fixed.regs .rbp).trans vs) (BitVec.isLt _)⟩
      ret := fun i hi => ?_ }
  · obtain ⟨⟨τ, h⟩, hdf, hpw⟩ := hH
    refine ⟨⟨τ, h.write (stOk hE (fun _ h => List.mem_singleton.mp h)) (hm.sameOutside_within (lim := [dF, (6, 0, 16)]) hA.wf (by decide +kernel)) (hm.kept_ro hA.wf) (fun q hq => .inl ?_) fun t ht => .inl ⟨ht, fun i hi hq => ?_⟩⟩, hm.df.trans hdf, hpw⟩
    · exact lim_st q hq
    · obtain ⟨⟨x, hx, hin⟩, -⟩ := h.txt t ht
      exact h.st_off (stOk hE (fun _ h => List.mem_singleton.mp h)) hx (hin.byte hi) (lim_st _ hq)
  · show (c266.envAt k g st.data).base 2 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (n := 24) (b := a.stackVec) (by show (c266.regions g)[2]? = _; rw [Cut.regions_get]; exact congrArg (fun x => some (x, 24)) ((hA.fixed.regs .rdx).trans hE.rdx))]
    exact BitVec.add_zero _
  · show (c266.envAt k g st.data).base 1 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (n := 240) (b := a.committed) (by show (c266.regions g)[1]? = _; rw [Cut.regions_get]; exact congrArg (fun x => some (x, 240)) ((hA.fixed.regs .rsi).trans hE.rsi))]
    exact BitVec.add_zero _
  · have h := found_usize hm r6 (o := 8) (v := .var 46) (by decide) (by decide +kernel)
    have h' : ((Sym.var 46).eval (c266.envAt k g st.data)) = BitVec.ofNat 64 (a.rest.length + 1) := hC.count
    rwa [h', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
  · have : (Whir.ladderShape a.μ a.ρ).length = (slotOf a).2.length := slot_length hE.adm
    omega
  · -- the return address is not written
    have eq : (rspOf m0 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat + i := toNat_add_ofNat _ _ (by omega)
    have hd : ∀ {lim : List (Nat × Nat × Nat)}, lim = [dF, (6, 0, 16)] → ¬ InLim (c266.envAt k g st.data) lim (rspOf m0 + BitVec.ofNat 64 i) := fun hl h => by
      subst hl
      obtain ⟨x, hx, b, n, hb, h1, h2⟩ := h
      have e1 := rsp_sub hE hS
      have e2 := rsp_sub hE hS2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · rw [r0] at hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        simp only at h1 h2; omega
      · rw [r6] at hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        simp only at h1 h2; omega
    have hm0 : (m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 i)).isSome := by
      have := hE.rtPre.1.2.2 (S + i) (by omega)
      rwa [show rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S + i) = rspOf m0 + BitVec.ofNat 64 i by rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]] at this
    refine ((hm.sameOutside_within (lim := [dF, (6, 0, 16)]) hA.wf (by decide +kernel)) _ (hd rfl)).trans (hA.frame _ ?_)
    rintro (h1 | h1 | h1 | h1)
    · exact hd rfl h1
    · exact h1.elim
    · refine h1 ⟨(rspOf m0 - BitVec.ofNat 64 336, 344), List.mem_cons_self, ?_⟩
      rw [inRange_iff (by rw [rsp_sub hE hS]; omega), rsp_sub hE hS, eq]; omega
    · rw [Option.isNone_iff_eq_none.mp h1] at hm0; cases hm0

/-- **From the entry of `pcs::open` to its call of the opening**, or a refused allocation. -/
theorem open_call {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} (hp : NativeRustcX64.Placed code k) (hmal : MallocSpec rt Sg) (hcpy : MemcpySpec rt Sg) (hfree : FreeSpec rt Sg) (hgrow : GrowOnce ProverX64V3Clmul.Runtime.AllocAbort rt Sg growLabel)
    (hSg : Sg + 336 ≤ S) (hS2 : 352 ≤ S) (h : PcsOpenPre rt S σ0 T pool wp tb cell sc a m0) (hn : a.rest.length < 512) (hStp : Names m0 k Stp) :
    Eventually (step1 Host.exe) (fun st => (st.pc = Kraken.label! openLabel ∧ ∃ g c ps p, OpenStart rt S σ0 a m0 g c ps p st.data) ∨ Stp st) ⟨m0, Host.addrOf k⟩ := by
  have hE := entryOf h
  have hz : a.z.length = a.μ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine Eventually.bind (ladder_step hp hmal hgrow hSg hE hStp) fun st h => h.elim (fun ⟨g, h⟩ => ?_) fun h => .done _ (.inr h)
  refine Eventually.bind (claims_done hp hmal hcpy hfree hSg hS2 hE hz hn hStp h) fun st h => h.elim (fun ⟨g, h⟩ => ?_) fun h => .done _ (.inr h)
  exact (call_step266 hp hS2 hE hn h).mono fun _ h => .inl h

end
end

#guard_axioms open_call

end ProverAsm.Whir.X64.PcsOpen
