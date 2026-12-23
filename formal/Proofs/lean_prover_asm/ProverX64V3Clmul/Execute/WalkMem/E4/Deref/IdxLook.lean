module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Prefix.LookEval

/-!
# `walk::<Mem>`'s inlined probe of the g-power index (x86-64): the lookup

The handlers look a key `y` up in the `Mem`'s g-power index with the same inlined code: the tag
byte of `y`'s home slot (`sTag`), then the slots from it (`sSlot`), the leaves' terms evaluated in
`Prefix.LookEval`. `idx_probe` follows that code under any invariant `I` of the loop at `s` that a
leaf writing nothing keeps: to the miss (`Index::find` is `None`) or to a leaf of the loop's walk at
the slot holding `y` (`Some e`), the handler's own code from there. The model's `g_log_below` for
either: `gLogBelow_found`, `gLogBelow_miss`.

`Deref`'s prefix (`Prefix.Look`) and `Jump`'s logarithms (`E3.Jump.Taken`) use it.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Hints.FindProof (Co mixB homeOf kOf probe_loop find_of_empty)
open ProverAsm.Model.Execute (Mem GPowTable)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Parameters (K)

@[expose] public section

/-! ## The model -/

/-- `g_log_below` by its table's: the logarithm and the table. Stated for any table, so that the
kernel cannot unfold `GPow`'s. -/
theorem gLogBelow_eq {T : Type} [GPowTable T] (x : Mem T) (y : K) (bound : Nat) :
    x.gLogBelow y bound =
      ((GPowTable.logBelow x.g y bound).1, { x with g := (GPowTable.logBelow x.g y bound).2 }) :=
  rfl

section
variable {x : Mem GPow} {y : K} {bound : Nat}

/-- **The index has `y`** with exponent `e`: `g_log_below` is it if below `bound`, the machine
unchanged. -/
theorem gLogBelow_found {e : Nat} (h : x.g.index.find y = some e) :
    x.gLogBelow y bound = (if e < bound then some e else none, x) := by
  have ht : GPowTable.logBelow x.g y bound = ((some e).filter (· < bound), x.g) :=
    ProverAsm.Model.Hints.GPow.logBelow_of_lookup_some h
  rw [gLogBelow_eq, ht]
  by_cases hb : e < bound <;> simp [hb, Option.filter]

/-- **The index misses `y`**: `g_log_below` is `GPow::log_miss`. -/
theorem gLogBelow_miss (h : x.g.index.find y = none) :
    x.gLogBelow y bound = ((x.g.logMiss y bound).1, { x with g := (x.g.logMiss y bound).2 }) := by
  have ht : GPowTable.logBelow x.g y bound = x.g.logMiss y bound :=
    ProverAsm.Model.Hints.GPow.logBelow_of_lookup_none h
  rw [gLogBelow_eq, ht]

end

/-! ## The probe -/

/-- **A leaf that writes nothing**, RSP `R`, each register of `ks` as at the start of a walk whose
state sets the registers `rs`: its own value, or the one `rs` sets. -/
def QuietAs (S : SState) (rs : List (Reg64 × Sym)) (ks : List Reg64) : Prop :=
  S.mem = [] ∧ S.reg .rsp = some (.ptr 0 8) ∧
    ∀ r ∈ ks, S.reg r = some (.reg r) ∨ ∃ p ∈ rs, p.1 = r ∧ S.reg r = some p.2

instance (S : SState) (rs : List (Reg64 × Sym)) (ks : List Reg64) : Decidable (QuietAs S rs ks) := by
  unfold QuietAs; infer_instance

/-- `Quiet` is `QuietAs` with no register set. -/
theorem Quiet.as {S : SState} {ks : List Reg64} (h : Quiet S ks) : QuietAs S [] ks :=
  ⟨h.1, h.2.1, fun r hr ↦ .inl (h.2.2 r hr)⟩

end

public section

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L : Nat}

/-- `QuietAs`'s registers keep their values from the walk's start. -/
theorem QuietAs.keep {S : SState} {rs : List (Reg64 × Sym)} {ks : List Reg64}
    (hq : ∀ r ∈ ks, S.reg r = some (.reg r) ∨ ∃ p ∈ rs, p.1 = r ∧ S.reg r = some p.2)
    {m m' : MachineData} {ex : List Region} {ro : List Nat} {ret : BitVec 64}
    (hm : Match (c.env m ex ro ret) S m')
    (hrs : ∀ p ∈ rs, m.regs.get64 p.1 = p.2.eval (c.env m ex ro ret)) :
    ∀ r ∈ ks, reg m' r = reg m r := by
  intro r hr
  rcases hq r hr with h | ⟨p, hp, rfl, h⟩
  · exact hm.regs r _ h
  · exact (hm.regs _ _ h).trans (hrs p hp).symm

/-- **The probe of the g-power index**, from the tag test (`iT`, `sTag tR .r12 rs`) of the key `y`'s
home slot under the invariant `I` of the loop at `s`, kept by a leaf that writes nothing: RAX the
mask, RCX the slot count, `sR` the tag bit's shift, `tR` the tags, R12 the home slot, the key `kS`
(`y` wherever memory and `ks` are as at the start). The walks: the tag test's (`iT`: the bit clear
to the miss `iM`, no slots the panic `iP`, else the loop `iL`) and the loop's (`iL`: an empty slot to
the miss, the leaves `fs` where the slot holds `y`, else the next slot). The tag test's and the
loop's other leaves store nothing and keep `ks`.

The machine reaches the miss with `Index::find y` `None`, `I`, memory and `ks` as at the tag test;
or a leaf of `fs`, from a machine `m` of the loop (`I`, memory and `ks` as at the tag test) in the
slot's environment, the slot's exponent `e` (its `8`, a `u32`), with `Some e`. -/
theorem idx_probe (hpl : Placed ExecuteMem.code k) {I : MachineData → Prop}
    (hIon : ∀ {m : MachineData}, I m → On c s L m)
    (hIq : ∀ {m m' : MachineData} {ex : List Region} {ro : List Nat} {ret : BitVec 64}
      {S : SState}, I m → (c.env m ex ro ret).WFRo → Match (c.env m ex ro ret) S m' → S.mem = [] →
      S.reg .rsp = some (.ptr 0 8) → I m')
    {iT iL iM iP : Nat} {cT cL : List Nat} {tR sR : Reg64} {kS : Sym}
    {rs : List (Reg64 × Sym)} {ks : List Reg64} {fs : List Leaf} {ST0 ST1 ST2 SL0 SL3 : SState}
    (hwT : NativeRustcX64.Sym.run ExecuteMem.code jt cT iT (sTag tR .r12 rs) = some
      [⟨[(clearC sR, true)], ST0, .at iM⟩, ⟨[(zeroC, true), (clearC sR, false)], ST1, .at iP⟩,
       ⟨[(zeroC, false), (clearC sR, false)], ST2, .at iL⟩])
    (hwL : NativeRustcX64.Sym.run ExecuteMem.code jt cL iL (sSlot .rcx .r12) = some
      (⟨[(emptyC, true)], SL0, .at iM⟩ :: fs ++
        [⟨[(keyC kS, false), (emptyC, false)], SL3, .at iL⟩]))
    (hfs : ∀ lf ∈ fs, (keyC kS, true) ∈ lf.conds ∧ (emptyC, false) ∈ lf.conds ∧
      ∃ i, lf.stop = .at i)
    (hT0 : QuietAs ST0 rs ks)
    (hT2 : QuietAs ST2 rs (.rax :: .r12 :: ks) ∧ ST2.reg .rcx = some (.load 2 80 8))
    (hL0 : Quiet SL0 ks) (hL3 : Quiet SL3 (.rax :: .rcx :: ks) ∧ SL3.reg .r12 = some nextS)
    {st : MachineState} (P : I st.data) (hpc : st.pc = Host.addrOf (k + iT)) {y : BitVec 64}
    (hkS : ∀ (m : MachineData) (ex : List Region), m.dmem = st.data.dmem →
      (∀ r ∈ ks, reg m r = reg st.data r) → kS.eval (c.env m ex [5] 0) = y)
    (hrax : reg st.data .rax = BitVec.ofNat 64 ((idxOf s.hm.gh s.mem.g).n - 1))
    (hrcx : reg st.data .rcx = BitVec.ofNat 64 (idxOf s.hm.gh s.mem.g).n)
    (hsR : reg st.data sR = mixB y >>> (idxOf s.hm.gh s.mem.g).e)
    (htR : reg st.data tR = s.hm.gh.index.tags)
    (hr12 : reg st.data .r12 = BitVec.ofNat 64 (homeOf (idxOf s.hm.gh s.mem.g) y))
    (hrs : ∀ p ∈ rs, st.data.regs.get64 p.1 = p.2.eval (c.env st.data
      [(s.hm.gh.index.tags + BitVec.ofNat 64 (homeOf (idxOf s.hm.gh s.mem.g) y), 1)] [5] 0))
    {R : MachineState → Prop}
    (miss : ∀ st' : MachineState, st'.pc = Host.addrOf (k + iM) → I st'.data →
      st'.data.dmem = st.data.dmem → (∀ r ∈ ks, reg st'.data r = reg st.data r) →
      s.mem.g.index.find (kOf y) = none → Eventually (step1 Host.exe) R st')
    (found : ∀ lf ∈ fs, ∀ (m : MachineData) (ex : List Region) (st' : MachineState) (e : Nat),
      I m → m.dmem = st.data.dmem → (∀ r ∈ ks, reg m r = reg st.data r) →
      (c.env m ex [5] 0).WFRo → lf.Holds (c.env m ex [5] 0) k st' →
      (c.env m ex [5] 0).load 5 8 4 = BitVec.ofNat 64 e → e < 2 ^ 32 →
      s.mem.g.index.find (kOf y) = some e → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hon := hIon P
  have H := hon.held
  have hco := H.co
  set co := idxOf s.hm.gh s.mem.g with hcoDef
  have hn2 := hco.n_pos
  have hhl := hco.home_lt y
  -- The tag test.
  obtain ⟨hwfT, hmT, hbT⟩ := hon.tag_env (tR := tR) (iR := .r12) (q := homeOf co y) hhl htR hr12
    (rs := rs) 0 hrs
  set envT := c.env st.data [(s.hm.gh.index.tags + BitVec.ofNat 64 (homeOf co y), 1)] [5] 0
    with henvT
  obtain ⟨t0mem, t0rsp, t0keep⟩ := hT0
  obtain ⟨⟨t2mem, t2rsp, t2keep⟩, t2rcx⟩ := hT2
  refine walk_then hpl hwT hwfT ⟨trivial, trivial, trivial, trivial⟩ hpc hmT
    ⟨fun st1 ⟨hm1, ⟨hc, _⟩, hpc1⟩ ↦ ?_, fun st1 ⟨_, ⟨hc, _⟩, _⟩ ↦ ?_,
      fun st1 ⟨hm1, ⟨_, hc, _⟩, hpc1⟩ ↦ ?_, trivial⟩
  · -- The tag bit clear: a miss.
    have hc' : (clearC sR).eval envT = true := hc
    rw [clearC_eval _ _ hbT] at hc'
    have hf := find_of_tag_clear hco (y := y) (r := envT.regs sR) hsR
      (by simp only [Bool.not_eq_true'] at hc'; exact hc')
    exact miss st1 hpc1 (hIq P hwfT hm1 t0mem t0rsp) (hm1.dmem_eq_ro hwfT t0mem)
      (QuietAs.keep t0keep hm1 hrs) hf
  · -- No slots: excluded.
    have hc' : zeroC.eval envT = true := hc
    rw [zeroC_eval (n := co.n) hrcx (lt_of_le_of_lt hco.n_le (by decide))] at hc'
    have := of_decide_eq_true hc'
    omega
  -- The loop, from the home slot.
  have P1 := hIq P hwfT hm1 t2mem t2rsp
  have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq_ro hwfT t2mem
  have k1 : ∀ r ∈ Reg64.rax :: .r12 :: ks, reg st1.data r = reg st.data r :=
    QuietAs.keep t2keep hm1 hrs
  have h1cx : reg st1.data .rcx = s.hm.gh.index.slots := (hm1.regs _ _ t2rcx).trans hon.l80
  obtain ⟨l0mem, l0rsp, l0keep⟩ := hL0
  obtain ⟨⟨l3mem, l3rsp, l3keep⟩, l3r12⟩ := hL3
  let Inv (j : Nat) (st2 : MachineState) : Prop :=
    st2.pc = Host.addrOf (k + iL) ∧ I st2.data ∧
      st2.data.dmem = st.data.dmem ∧ reg st2.data .rax = BitVec.ofNat 64 (co.n - 1) ∧
      reg st2.data .rcx = s.hm.gh.index.slots ∧
      reg st2.data .r12 = BitVec.ofNat 64 ((homeOf co y + j) % co.n) ∧
      ∀ r ∈ ks, reg st2.data r = reg st.data r
  refine probe_loop (c := co) hco.wf (y := y) Inv
    (fun j st2 ⟨hpc2, P2, hd2, h2ax, h2cx, h2r12, k2⟩ hj hfull next ↦ ?_)
    ⟨hpc1, P1, hd1, (k1 .rax (by simp)).trans hrax, h1cx,
      by rw [Nat.add_zero, Nat.mod_eq_of_lt hhl, k1 .r12 (by simp)]; exact hr12,
      fun r hr ↦ k1 r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))⟩
  -- One slot, `q` (offset `j` from the home slot).
  set q := (homeOf co y + j) % co.n with hqDef
  have hq : q < co.n := Nat.mod_lt _ (by omega)
  have hon2 := hIon P2
  obtain ⟨hwfS, hmS, hkeyS, hexpS⟩ := hon2.slot_env (pR := .rcx) (iR := .r12) hq h2cx h2r12
    (rs := []) 0 (by simp)
  set envS := c.env st2.data [(s.hm.gh.index.slots + BitVec.ofNat 64 (16 * q), 16)] [5] 0
    with henvS
  have hb5 : envS.base 5 = s.hm.gh.index.slots + BitVec.ofNat 64 (16 * q) :=
    Env.base_eq (show (c.fixedRegs ++ _)[5]? = some _ from rfl)
  have hkeyS' : envS.load 5 0 8 = (co.t.slots[q]!).1.lane.toBitVec := hkeyS
  have he32 : (co.t.slots[q]!).2 < 2 ^ 32 :=
    lt_of_lt_of_eq (E1.wordAt_lt hexpS) (by norm_num)
  have hexp : envS.load 5 8 4 = BitVec.ofNat 64 (co.t.slots[q]!).2 :=
    E1.load_of_wordAt (by rw [hb5]; exact hexpS)
  have hkS2 : kS.eval envS = y := hkS st2.data _ hd2 k2
  refine walk_cases hpl hwL hwfS (fun lf hlf ↦ ?_) hpc2 hmS fun lf hlf st3 hH0 ↦ ?_
  · -- Every leaf is at a cut.
    rcases List.mem_append.mp hlf with hlf | hlf
    · rcases List.mem_cons.mp hlf with rfl | hlf
      · trivial
      · obtain ⟨-, -, i, hi⟩ := hfs lf hlf
        rw [hi]; trivial
    · rw [List.mem_singleton.mp hlf]; trivial
  have hH := hH0
  obtain ⟨hm3, hc, hpc3⟩ := hH0
  rcases List.mem_append.mp hlf with hlf | hlf
  rotate_left
  · -- Another key: the next slot.
    obtain rfl := List.mem_singleton.mp hlf
    have hk' : (keyC kS).eval envS = false := hc.1
    have hne' : emptyC.eval envS = false := hc.2.1
    rw [keyC_eval hkeyS', hkS2] at hk'
    rw [emptyC_eval hkeyS'] at hne'
    have k3 : ∀ r ∈ Reg64.rax :: .rcx :: ks, reg st3.data r = reg st2.data r :=
      fun r hr ↦ hm3.regs r _ (l3keep r hr)
    refine next st3 (fun h0 ↦ ?_) (fun h1 ↦ ?_) ⟨hpc3, hIq P2 hwfS hm3 l3mem l3rsp,
      (hm3.dmem_eq_ro hwfS l3mem).trans hd2,
      (k3 .rax (by simp)).trans h2ax, (k3 .rcx (by simp)).trans h2cx, ?_,
      fun r hr ↦ (k3 r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))).trans (k2 r hr)⟩
    · exact absurd (k_eq_zero.mp h0) (of_decide_eq_false hne')
    · rw [h1] at hk'
      exact of_decide_eq_false hk' (UInt64.toBitVec_ofBitVec y)
    · rw [show reg st3.data .r12 = _ from hm3.regs _ _ l3r12,
        nextS_eval hco hq h2r12 h2ax, ← Nat.add_assoc, Nat.add_mod (homeOf co y + j) 1, ← hqDef]
      rw [show (1 : Nat) % co.n = 1 from Nat.mod_eq_of_lt (by omega)]
  rcases List.mem_cons.mp hlf with rfl | hlf
  · -- An empty slot: a miss.
    have hc' : emptyC.eval envS = true := hc.1
    rw [emptyC_eval hkeyS'] at hc'
    have h0 : (co.t.slots[q]!).1 = 0 := k_eq_zero.mpr (of_decide_eq_true hc')
    exact miss st3 hpc3 (hIq P2 hwfS hm3 l0mem l0rsp) ((hm3.dmem_eq_ro hwfS l0mem).trans hd2)
      (fun r hr ↦ (hm3.regs r _ (l0keep r hr)).trans (k2 r hr))
      (find_of_empty hco.wf hj hfull h0)
  · -- `y` in the slot: `Index::find` gives its exponent.
    obtain ⟨hk, hne, -⟩ := hfs lf hlf
    have hk' : (keyC kS).eval envS = true := mem_of_allOf hc hk
    have hne' : emptyC.eval envS = false := mem_of_allOf hc hne
    rw [keyC_eval hkeyS', hkS2] at hk'
    rw [emptyC_eval hkeyS'] at hne'
    exact found lf hlf st2.data _ st3 _ P2 hd2 k2 hwfS hH hexp he32
      (find_of_slot hco.wf hq (of_decide_eq_true hk') (of_decide_eq_false hne'))

end

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref
