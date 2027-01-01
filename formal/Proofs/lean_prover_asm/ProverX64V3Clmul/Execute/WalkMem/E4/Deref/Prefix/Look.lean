module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.IdxLook

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): the inlined probe of the g-power index

The prefix looks up the pointer `p` (3470–3489) and the product `p · g^o2` (4809–4828) in the
`Mem`'s g-power index with the same code: the tag byte of the key's home slot, then the slots from
it (`IdxProbe`), the leaves' terms evaluated in `Prefix.LookEval`.

`probe`: `IdxLook.idx_probe` under `PSt`, from the tag test with the key `y` in register `kR`: a
miss (`Index::find` is `None`) or `y` found with its exponent `e` (`Some e`), split at `MAX_CELLS`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Hints.FindProof (Co mixB homeOf kOf idx_eq ctz_pow probe_loop FullBelow
  slotAt find_of_empty)
open LeanVM.Semantics (DerefMode)
open LeanVM.Parameters (K)

public section

/-! ## The probe -/

variable [Host] {k : Nat} {c : Ctx} {s0 : LS} {L : Nat} {m0 : MachineData} {o3 : Nat}
  {mode : DerefMode}

/-- **The probe of the g-power index**, from the tag test (`iT`, `sTag tR .r12`) of the key `y`'s
home slot: RAX the mask, RCX the slot count, RDX the tag bit's shift, `tR` the tags, R12 the home
slot, `kR` the key. The walks: the tag test's (`iT`: the bit clear to the miss `iM`, no slots the
panic, else the loop `iL`) and the loop's (`iL`: an empty slot to the miss, `y` found to `iF` with
its exponent (`exR`) below `MAX_CELLS` (`fC`) or else to `iW`, the next slot). Every leaf stores
nothing and keeps `ks` (`kR` among them); the found leaves also load the frame slots `xs`.

The machine reaches the miss with `Index::find y` `None`, or a found leaf with `Some e`; `PSt`,
memory and `ks` as at the tag test. -/
theorem probe (hpl : Placed ExecuteMem.code k) {iT iL iM iF iW iP : Nat} {cT cL : List Nat}
    {tR kR exR : Reg64} {fC : SBool} {ks : List Reg64} {xs : List (Reg64 × Nat)}
    {ST0 ST1 ST2 SL0 SL1 SL2 SL3 : SState}
    (hwT : NativeRustcX64.Sym.run ExecuteMem.code jt cT iT (sTag tR .r12) = some
      [⟨[(clearC .rdx, true)], ST0, .at iM⟩, ⟨[(zeroC, true), (clearC .rdx, false)], ST1, .at iP⟩,
       ⟨[(zeroC, false), (clearC .rdx, false)], ST2, .at iL⟩])
    (hwL : NativeRustcX64.Sym.run ExecuteMem.code jt cL iL (sSlot .rcx .r12) = some
      [⟨[(emptyC, true)], SL0, .at iM⟩,
       ⟨[(fC, true), (keyC (.reg kR), true), (emptyC, false)], SL1, .at iF⟩,
       ⟨[(fC, false), (keyC (.reg kR), true), (emptyC, false)], SL2, .at iW⟩,
       ⟨[(keyC (.reg kR), false), (emptyC, false)], SL3, .at iL⟩])
    (hT0 : Quiet ST0 ks) (hT2 : Quiet ST2 (.rax :: .r12 :: ks) ∧ ST2.reg .rcx = some (.load 2 80 8))
    (hL0 : Quiet SL0 ks)
    (hL1 : Quiet SL1 ks ∧ SL1.reg exR = some (.load 5 8 4) ∧
      ∀ p ∈ xs, SL1.reg p.1 = some (.load 0 (p.2 + 8) 8))
    (hL2 : Quiet SL2 ks ∧ SL2.reg exR = some (.load 5 8 4) ∧
      ∀ p ∈ xs, SL2.reg p.1 = some (.load 0 (p.2 + 8) 8))
    (hL3 : Quiet SL3 (.rax :: .rcx :: ks) ∧ SL3.reg .r12 = some nextS)
    (hfC : ∀ (env : Env) (e : Nat), env.load 5 8 4 = BitVec.ofNat 64 e → e < 2 ^ 32 →
      fC.eval env = decide (e < 268435456))
    (hkR : kR ∈ ks) {s : LS} {st : MachineState} (P : PSt c s0 L m0 o3 mode s st.data)
    (hpc : st.pc = Host.addrOf (k + iT)) {y : BitVec 64}
    (hrax : reg st.data .rax = BitVec.ofNat 64 ((idxOf s.hm.gh s.mem.g).n - 1))
    (hrcx : reg st.data .rcx = BitVec.ofNat 64 (idxOf s.hm.gh s.mem.g).n)
    (hrdx : reg st.data .rdx = mixB y >>> (idxOf s.hm.gh s.mem.g).e)
    (htR : reg st.data tR = s.hm.gh.index.tags)
    (hr12 : reg st.data .r12 = BitVec.ofNat 64 (homeOf (idxOf s.hm.gh s.mem.g) y))
    (hkey : reg st.data kR = y) {R : MachineState → Prop}
    (miss : ∀ st' : MachineState, st'.pc = Host.addrOf (k + iM) → PSt c s0 L m0 o3 mode s st'.data →
      st'.data.dmem = st.data.dmem → (∀ r ∈ ks, reg st'.data r = reg st.data r) →
      s.mem.g.index.find (kOf y) = none → Eventually (step1 Host.exe) R st')
    (found : ∀ (st' : MachineState) (e : Nat),
      (st'.pc = Host.addrOf (k + iF) ∧ e < 268435456 ∨
        st'.pc = Host.addrOf (k + iW) ∧ 268435456 ≤ e) →
      PSt c s0 L m0 o3 mode s st'.data → st'.data.dmem = st.data.dmem →
      (∀ r ∈ ks, reg st'.data r = reg st.data r) → reg st'.data exR = BitVec.ofNat 64 e →
      (∀ p ∈ xs, ∀ v, WordAt st.data.dmem (c.slot p.2) 8 v → reg st'.data p.1 = BitVec.ofNat 64 v) →
      s.mem.g.index.find (kOf y) = some e → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨⟨l1mem, l1rsp, l1keep⟩, l1ex, l1xs⟩ := hL1
  obtain ⟨⟨l2mem, l2rsp, l2keep⟩, l2ex, l2xs⟩ := hL2
  refine idx_probe hpl (I := PSt c s0 L m0 o3 mode s) (fun P ↦ P.on)
    (fun P hwf hm hmem hrsp ↦ (P.quiet hwf hm hmem hrsp).1) (rs := [])
    (fs := [⟨[(fC, true), (keyC (.reg kR), true), (emptyC, false)], SL1, .at iF⟩,
      ⟨[(fC, false), (keyC (.reg kR), true), (emptyC, false)], SL2, .at iW⟩])
    hwT hwL (fun lf hlf ↦ ?_) hT0.as ⟨hT2.1.as, hT2.2⟩ hL0 hL3 P hpc
    (fun m _ _ hk ↦ (hk kR hkR).trans hkey) hrax hrcx hrdx htR hr12 (by simp) miss
    fun lf hlf m ex st' e P' hd hk hwf ⟨hm3, hc, hpc3⟩ hexp he32 hf ↦ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl <;>
      exact ⟨List.mem_cons_of_mem _ List.mem_cons_self,
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), _, rfl⟩
  -- The frame slots `xs`, through a leaf that loads them.
  have hxs : ∀ {S : SState} {st3 : MachineState}, Match (c.env m ex [5] 0) S st3.data →
      (∀ p ∈ xs, S.reg p.1 = some (.load 0 (p.2 + 8) 8)) →
      ∀ p ∈ xs, ∀ v, WordAt st.data.dmem (c.slot p.2) 8 v → reg st3.data p.1 = BitVec.ofNat 64 v :=
    fun hm3 hS p hp v hv ↦ (hm3.regs _ _ (hS p hp)).trans (E3.slot_load (by rw [hd]; exact hv))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · -- The exponent below `MAX_CELLS`.
    have hf' : fC.eval _ = true := hc.1
    rw [hfC _ _ hexp he32] at hf'
    obtain ⟨P3, hd3⟩ := P'.quiet hwf hm3 l1mem l1rsp
    exact found st' e (.inl ⟨hpc3, of_decide_eq_true hf'⟩) P3 (hd3.trans hd)
      (fun r hr ↦ (hm3.regs r _ (l1keep r hr)).trans (hk r hr)) ((hm3.regs _ _ l1ex).trans hexp)
      (hxs hm3 l1xs) hf
  · -- The exponent past `MAX_CELLS`.
    have hf' : fC.eval _ = false := hc.1
    rw [hfC _ _ hexp he32] at hf'
    obtain ⟨P3, hd3⟩ := P'.quiet hwf hm3 l2mem l2rsp
    exact found st' e (.inr ⟨hpc3, by have := of_decide_eq_false hf'; omega⟩) P3 (hd3.trans hd)
      (fun r hr ↦ (hm3.regs r _ (l2keep r hr)).trans (hk r hr)) ((hm3.regs _ _ l2ex).trans hexp)
      (hxs hm3 l2xs) hf

end

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref
