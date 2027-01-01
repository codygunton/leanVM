module

public import ProverX64V3Clmul.Shim.StartK.FGIns
public import ProverX64V3Clmul.Shim.StartK.FGVw4
public import ProverX64V3Clmul.Shim.StartK.FGL91
public import ProverX64V3Clmul.Shim.StartK.FGGroup
public import ProverX64V3Clmul.Shim.StartK.FGDrops

/-!
# `start`'s phase F: its loops

Phase F from `group` to `vwOp` or `errMap`:
- `hint_loop`: a run's records, `hint` → `dh` → `pushed` → `hint`, its measure `RBP` (ghost `73`,
  `88` times the records of the run left); out at `dhErr` (to `errMap`) or `ins`;
- `lists_loop`: the lists, `head4` → `tw` → `vw4` → the run's loop → `ins` → `dropt` → `head4`, its
  measure RBX (ghost `60`, the records left), which `vw4` lowers by the run's count (the records at
  `tw` and `vw4` are the same: `RecsAt.unique`); out at `l91` or `errMap`;
- `phaseF`: from `group`, through `l91`, to `vwOp` or `errMap`.
-/

namespace ProverX64V3Clmul.Shim.StartK

set_option linter.unusedSectionVars false

open ProverX64V3Clmul.Shim.Start
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End ProverAsm.Model.Shim
open ProverAsm.Model.Execute (RHint Op)
open ProverX64V3Clmul.Prove.LeanvmProverPinStart (code)

@[expose] public section

/-- A ghost a call leaves as it was: not a result, its substitution's value the ghost's. -/
theorem gC_keep [Kraken.Labels] {σs : List (Nat × Sym)} {res : List (Reg64 × Nat)}
    {resM : List (Nat × Nat × Nat)} {env : Env} {d : MachineData} {j : Nat}
    (h1 : res.find? (fun q ↦ q.2 == j) = none) (h2 : resM.find? (fun q ↦ q.2.2 == j) = none)
    (h3 : (sv σs j).eval env = env.vars j) : gC σs res resM env d j = env.vars j := by
  rw [gC_sv h1 h2, h3]

/-- An edge's ghost its substitution leaves as it was. -/
theorem gOf_keep [Kraken.Labels] {σs : List (Nat × Sym)} {env : Env} {j : Nat}
    (h : (sv σs j).eval env = env.vars j) : gOf σs env j = env.vars j := h

section
variable [Host] {c : SC}

/-- **Two `RecsAt` at one pointer** hold the same records. -/
theorem RecsAt.unique (h : SHyp c) {prog prog' : List Op} {m m' : List (Nat × List RHint)}
    {p : BitVec 64} {rest rest' : List (List Nat)} {lists lists' : Nat}
    (hR : RecsAt c prog m p rest lists) (hR' : RecsAt c prog' m' p rest' lists')
    (hne : rest ≠ []) (hne' : rest' ≠ []) : rest = rest' := by
  obtain ⟨i, rfl, hp⟩ := hR.1
  obtain ⟨i', rfl, hp'⟩ := hR'.1
  have hi : i < c.A.hints.length := by
    by_contra hc; exact hne (List.drop_eq_nil_of_le (by omega))
  have hi' : i' < c.A.hints.length := by
    by_contra hc; exact hne' (List.drop_eq_nil_of_le (by omega))
  have e := congrArg BitVec.toNat (hp.symm.trans hp')
  rw [rec_toNat h hi, rec_toNat h hi'] at e
  rw [show i = i' by omega]

/-! ## A run's records -/

/-- **A run's records**, from `hint` with RBX (ghost `60`) `y`: to `errMap` on `decode_hint`'s
failure, or `ins` with RBX still `y`. -/
theorem hint_loop (h : SHyp c) (hp : Placed code c.k) (hdec : DecodeHintSpec c.rt c.S)
    (hpush : PushMutSpecH ProverX64V3Clmul.Isa.IsaRHintPushMut.entryLabel 40 c.rt c.S)
    (hins : HintsInsertSpec c.H c.rt c.S) (hdrop : RHintVecDropSpec c.rt c.S)
    {Q : MachineState → Prop} {y : BitVec 64}
    (kMap : ∀ g s, AtS c errMap (PErrMap c) g s → Eventually (step1 Host.exe) Q s)
    (kIns : ∀ g s, AtS c ins (PIns c) g s → g 60 = y → Eventually (step1 Host.exe) Q s)
    {g : Nat → BitVec 64} {s : MachineState} (hA : AtS c hint (PHint c) g s) (hy : g 60 = y) :
    Eventually (step1 Host.exe) Q s := by
  refine NativeRustcX64.Sym.loop
    (fun n s ↦ ∃ g, AtS c hint (PHint c) g s ∧ (g 73).toNat = n ∧ g 60 = y)
    (fun n s hI ↦ ?_) ⟨g, hA, rfl, hy⟩
  obtain ⟨g, hA, rfl, hy⟩ := hI
  -- The run's records left: `88 k`, `k ≥ 1`.
  obtain ⟨_o, _n, _p, _m, _l, _a, rest, acc, hR, hne, -, -, -, hlt, -, h73, -⟩ := hA.p
  obtain ⟨i, hrest, -⟩ := hR.1
  obtain ⟨-, h32⟩ := rest_facts h hrest hne
  have hrl := runLen_le rest
  refine At2.walk hp hA wHint ⟨rfl, trivial⟩ ⟨fun s1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  refine (hint_dh h hdec hA hm hpc).bind fun s2 h2 ↦ ?_
  have k1 : ∀ j, j = 60 ∨ j = 73 →
      gC σHint0_dh [] dhM (hint.envAt c.k g s.data) s2.data j = g j := by
    rintro j (rfl | rfl) <;> exact gC_keep rfl rfl rfl
  refine At2.walk hp h2 wDh ⟨trivial, rfl, trivial⟩
    ⟨fun s3 ⟨hm, hc, hpc⟩ ↦ (dhErr_step h hp hdrop kMap _ s3 (dh_dhErr h h2 hm hc.1 hpc)).mono
      fun _ hq ↦ .inl hq, fun s3 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  refine (dh_pushed h hpush h2 hm hc.1 hpc).bind fun s4 h4 ↦ ?_
  have k2 : ∀ j, j = 60 ∨ j = 73 → gC σDh1_pushed [] pushM
      (dh.envAt c.k (gC σHint0_dh [] dhM (hint.envAt c.k g s.data) s2.data) s2.data) s4.data j =
        g j := by
    rintro j hj
    rw [gC_keep rfl (by rcases hj with rfl | rfl <;> rfl) (by rcases hj with rfl | rfl <;> rfl)]
    exact k1 j hj
  refine At2.walk hp h4 wPushed ⟨trivial, rfl, trivial⟩
    ⟨fun s5 ⟨hm, hc, hpc⟩ ↦ .done _ (.inr ⟨_, ?_, _, pushed_hint h h4 hm hc.1 hpc, rfl, ?_⟩),
      fun s5 ⟨hm, hc, hpc⟩ ↦ (pushed_ins h hins h4 hm hc.1 hpc).bind fun s6 h6 ↦
        (kIns _ s6 h6 ?_).mono fun _ hq ↦ .inl hq, trivial⟩
  · -- `RBP` less `88`.
    rw [gOf_some rfl]
    show (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551528) (gC σDh1_pushed [] pushM
      (dh.envAt c.k (gC σHint0_dh [] dhM (hint.envAt c.k g s.data) s2.data) s2.data) s4.data 73)).toNat < _
    rw [k2 73 (.inr rfl), h73, show runLen rest - acc.length = (runLen rest - acc.length - 1) + 1 by omega,
      addNeg88 (lt64_88 (by omega)), BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have hk : 88 * (runLen rest - acc.length - 1 + 1) < 2 ^ 64 := lt64_88 (by omega)
    generalize hN : (2 : Nat) ^ 64 = N at hk ⊢
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hk]
    omega
  · rw [gOf_some rfl]; exact (k2 60 (.inl rfl)).trans hy
  · rw [gC_keep rfl rfl rfl]; exact (k2 60 (.inl rfl)).trans hy

/-! ## The lists -/

/-- **The lists**: from `head4`, to `l91` (no record left) or `errMap`. -/
theorem lists_loop (h : SHyp c) (hp : Placed code c.k) (hdec : DecodeHintSpec c.rt c.S)
    (hpush : PushMutSpecH ProverX64V3Clmul.Isa.IsaRHintPushMut.entryLabel 40 c.rt c.S)
    (hins : HintsInsertSpec c.H c.rt c.S) (hdrop : RHintVecDropSpec c.rt c.S)
    (hdropO : OptRHintVecDropSpec c.rt c.S)
    (hvw : Callees.VecWith.VwSpecAl Callees.VecWith.rhintSym 8 40 c.rt c.S) {Q : MachineState → Prop}
    (kMap : ∀ g s, AtS c errMap (PErrMap c) g s → Eventually (step1 Host.exe) Q s)
    (kL91 : ∀ g s, AtS c l91 (PL91 c) g s → Eventually (step1 Host.exe) Q s)
    {g : Nat → BitVec 64} {s : MachineState} (hA : AtS c head4 (PHead4 c) g s) :
    Eventually (step1 Host.exe) Q s := by
  refine NativeRustcX64.Sym.loop
    (fun n s ↦ ∃ g, AtS c head4 (PHead4 c) g s ∧ (g 60).toNat = n)
    (fun n s hI ↦ ?_) ⟨g, hA, rfl⟩
  obtain ⟨g, hA, rfl⟩ := hI
  have kMap' : ∀ g' s', AtS c errMap (PErrMap c) g' s' → Eventually (step1 Host.exe)
      (fun s'' ↦ Q s'' ∨ ∃ n' < (g 60).toNat, ∃ g, AtS c head4 (PHead4 c) g s'' ∧ (g 60).toNat = n')
      s' :=
    fun g' s' h' ↦ (kMap g' s' h').mono fun _ hq ↦ .inl hq
  obtain ⟨_o, _n, _p, _m, _l, _a, rest, -, -, hR, hne, h60⟩ := hA.p
  refine head4_step h hp (fun g1 s1 h1 e61 ↦ tw_loop h hp
    (tw_vw h hvw (x := g 61) fun g2 s2 h2 e2 ↦ ?_) h1 e61) hA
  -- `vw4`: the run's count off the records left.
  obtain ⟨_o2, _n2, _p2, _m2, _l2, _a2, rest2, hR2, hne2, -, h60', -⟩ := h2.p
  rw [e2] at hR2
  have hrr : rest = rest2 := RecsAt.unique h hR hR2 hne hne2
  subst hrr
  have hpos : 0 < runLen rest := by
    obtain ⟨f, tl, rfl⟩ := List.exists_cons_of_ne_nil hne
    exact runLen_pos
  have hlen0 := List.length_pos_iff.mpr hne
  have hlt : (g2 60).toNat < (g 60).toNat := by rw [h60', h60]; omega
  refine At2.walk hp h2 wVw4 ⟨trivial, rfl, trivial, trivial⟩
    ⟨fun s3 ⟨hm, hc, hpc⟩ ↦ kMap' _ s3 (vw4_errMap h h2 hm hc.1 hpc),
      fun s3 ⟨_, hc, _⟩ ↦ (vw4_dead h2 hc.1).elim,
      fun s3 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  refine hint_loop h hp hdec hpush hins hdrop kMap' (y := g2 60) (fun g4 s4 h4 e4 ↦ ?_)
    (vw4_hint h h2 hm hc.2.1 hpc) (by rw [gOf_some rfl]; rfl)
  -- `ins` to `dropt` to `head4` or `l91`.
  refine At2.walk hp h4 wIns ⟨rfl, trivial⟩ ⟨fun s5 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  refine (ins_dropt h hdropO h4 hm hpc).bind fun s6 h6 ↦ ?_
  refine At2.walk hp h6 wDropt ⟨trivial, trivial, trivial⟩
    ⟨fun s7 ⟨hm, hc, hpc⟩ ↦ .done _ (.inr ⟨_, ?_, _, dropt_head4 h h6 hm hc.1 hpc, rfl⟩),
      fun s7 ⟨hm, hc, hpc⟩ ↦ (kL91 _ s7 (dropt_l91 h h6 hm hc.1 hpc)).mono fun _ hq ↦ .inl hq,
      trivial⟩
  rw [gOf_some rfl]
  show (gOf σIns0_dropt (ins.envAt c.k g4 s4.data) 60).toNat < _
  rw [gOf_some rfl]
  show (g4 60).toNat < _
  rw [e4]
  exact hlt

/-! ## Phase F -/

/-- **Phase F**: from `group`, to `vwOp` (the witness's `Vec`) or `errMap`. -/
theorem phaseF (h : SHyp c) (hp : Placed code c.k) (hdec : DecodeHintSpec c.rt c.S)
    (hpush : PushMutSpecH ProverX64V3Clmul.Isa.IsaRHintPushMut.entryLabel 40 c.rt c.S)
    (hins : HintsInsertSpec c.H c.rt c.S) (hdrop : RHintVecDropSpec c.rt c.S)
    (hdropO : OptRHintVecDropSpec c.rt c.S)
    (hvw : Callees.VecWith.VwSpecAl Callees.VecWith.rhintSym 8 40 c.rt c.S)
    (hvwO : Callees.VecWith.VwSpecAl Callees.VecWith.opSym 8 48 c.rt c.S) {Q : MachineState → Prop}
    (kMap : ∀ g s, AtS c errMap (PErrMap c) g s → Eventually (step1 Host.exe) Q s)
    (kVwOp : ∀ g s, AtS c vwOp (PVwOp c) g s → Eventually (step1 Host.exe) Q s) :
    ∀ g s, AtS c group (PGroup c) g s → Eventually (step1 Host.exe) Q s := by
  have kL91 : ∀ g s, AtS c l91 (PL91 c) g s → Eventually (step1 Host.exe) Q s := fun g s hA ↦
    At2.walk hp hA wL91 ⟨trivial, rfl, trivial⟩
      ⟨fun s1 ⟨hm, hc, hpc⟩ ↦ kMap _ s1 (l91_errMap h hA hm hc.1 hpc),
        fun s1 ⟨hm, hc, hpc⟩ ↦ (l91_vwOp h hvwO hA hm hc.1 hpc).bind fun s2 h2 ↦ kVwOp _ s2 h2,
        trivial⟩
  exact group_step h hp kL91 fun g s hA ↦
    lists_loop h hp hdec hpush hins hdrop hdropO hvw kMap kL91 hA

end

end

end ProverX64V3Clmul.Shim.StartK
