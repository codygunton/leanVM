module

public import ProverAsm.Runtime.X64.Topology.Stat.Kit
public import ProverAsm.Runtime.X64.Topology.IoEnv

/-!
# Calls between the file status functions

- `Md.io`: a callee's entry `IoOk`. `Md.ioTail`: a tail callee's.
- `frm_outN`: a part of the frame as a callee's result. `frm_g`: a callee that writes it and the statics.
- `Md.errno`: the call of `__errno_location`.
- `byte0`, `frm_cstr`: a string in the frame.
-/

namespace ProverAsm.Runtime.Topo.Stat

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Spawn (Fn env Wins LimIn limLow frm Wr ptr_frm frm_top wins_nil)
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)

public section

section
variable [Kraken.Labels] {rt : Runtime} {S F S' : Nat} {σ0 σ : RtState} {tb : BitVec 64} {L : List Blk}
  {m0 m m1 : MachineData} {out : Option Blk} {pu : List (Reg64 × Nat)} {cs : List Reg64} {d n o : Nat}
  {kr : List (Reg64 × BitVec 64)} {a p : BitVec 64} {vars : Nat → BitVec 64} {ret : BitVec 64} {wins ws rs : List Blk}

/-- What a function writes, of the named bytes: the statics of `IoG`. -/
theorem wsF_named (ho : ∀ o ∈ out, OutN σ0 S tb m0 o.1 o.2) (h : InBlks (wsF out) p) : ¬ Named tb p ∨ IoG p := by
  obtain ⟨w, hw, hp⟩ := h
  rcases List.mem_append.mp hw with hw | hw
  · obtain ⟨i, hi, rfl⟩ := inRange_off hp
    exact .inl ((ho w (Option.mem_toList.mp hw)).2 i hi)
  · exact .inr (ws_io ⟨w, hw, hp⟩)

/-- **A callee's entry**, RSP at the frame's base. -/
theorem Md.io (h : IoOk rt S σ0 tb [] m0) (hW : ∀ p, InBlks ws p → ¬ Named tb p ∨ IoG p)
    (hf : Fn rt S F σ0 [] ws rs m0) (hM : Md rt S F σ0 [] ws σ0.live m0 pu cs 0 σ L kr m) (hS : F + S' ≤ S)
    (h16 : F % 16 = 0) : IoOk rt S' σ tb [] m := by
  have hok := hM.callOk hf hS h16 (tk := []) (L' := L) (.refl _)
  exact ⟨hok, hM.body.keysIo hf.pre h.2.1 (fun _ hp ↦ absurd hp not_inBlks_nil) (fun _ hp ↦ hp.imp id (hW _))
    (hM.rsp.trans (BitVec.add_zero _)) hS hok.1.2.2, fun _ hp ↦ absurd hp not_inBlks_nil⟩

/-- **A tail callee's entry**, with the function's own stack. -/
theorem ioTail (h : IoOk rt S σ0 tb [] m0) (hW : ∀ p, InBlks ws p → ¬ Named tb p ∨ IoG p)
    (hf : Fn rt S F σ0 [] ws rs m0) (hB : Body rt σ0 [] (Wr S ws m0) σ0.live m0 σ L m)
    (hr : rspOf m = rspOf m0) (hd : m.df = false) (hS : S' ≤ S) : IoOk rt S' σ tb [] m := by
  have hr' : rspOf m = rspOf m0 - BitVec.ofNat 64 0 := hr.trans (BitVec.sub_zero _).symm
  have hok : CallOk rt S' σ [] m := hB.callOk (j := 0) (tk := []) (L' := L) hf.ok hr' (by omega) rfl hd (.refl _)
  exact ⟨hok, hB.keysIo hf.pre h.2.1 (fun _ hp ↦ absurd hp not_inBlks_nil) (fun _ hp ↦ hp.imp id (hW _)) hr' (by omega)
    hok.1.2.2, fun _ hp ↦ absurd hp not_inBlks_nil⟩

/-- **Part of the frame as a callee's result.** -/
theorem frm_outN (h : IoOk rt S σ0 tb [] m0) (hf : Fn rt S F σ0 [] ws rs m0)
    (hM : Md rt S F σ0 [] ws σ0.live m0 pu cs 0 σ L kr m) (hS : F + S' ≤ S) (h8 : 8 ≤ o) (hn : o + n ≤ F + 8) :
    OutN σ S' tb m (frm F m0 + BitVec.ofNat 64 o) n :=
  ⟨(hf.frm_out hM.body (hM.rsp.trans (BitVec.add_zero _)) hS h8 hn).1, fun i hi hp ↦ (h.2.1.named hp).2.1 (by
    rw [addr_add]
    exact hf.frm_scr (by omega))⟩

/-- The statics are not in the frame. -/
theorem frm_iog (hf : Fn rt S F σ0 [] (wsF out) rsI m0) (ho : o < F + 8) : ¬ IoG (frm F m0 + BitVec.ofNat 64 o) :=
  fun h ↦ (hf.ws_byte (io_ws_in h)).2.2 (hf.frm_scr ho)

/-- **A callee's writes** to `n` bytes at `o` of the frame and to the statics, for `Md.call`. -/
theorem frm_g {b : Nat} (hf : Fn rt S F σ0 [] (wsF out) rsI m0) (hn : o + n ≤ F) (hb : o + n ≤ b) :
    (∀ p, InRange (frm F m0 + BitVec.ofNat 64 o) n p ∨ IoG p → Wr S (wsF out) m0 p ∨ InBlks L p) ∧
      ∀ o', b ≤ o' → o' < F + 8 → ¬ (InRange (frm F m0 + BitVec.ofNat 64 o) n (frm F m0 + BitVec.ofNat 64 o') ∨
        IoG (frm F m0 + BitVec.ofNat 64 o')) :=
  ⟨fun _ hp ↦ .inl (hp.elim (hf.frm_wr hn) fun h ↦ .inr (io_ws_in h)), fun o' h1 h2 hp ↦
    hp.elim (hf.frm_off (by omega) h2 (.inr (by omega))) (frm_iog hf h2)⟩

/-- The same of a callee that writes no static. -/
theorem frm_g0 {b : Nat} (hf : Fn rt S F σ0 [] (wsF out) rsI m0) (hn : o + n ≤ F) (hb : o + n ≤ b) :
    (∀ p, InRange (frm F m0 + BitVec.ofNat 64 o) n p → Wr S (wsF out) m0 p ∨ InBlks L p) ∧
      ∀ o', b ≤ o' → o' < F + 8 → ¬ InRange (frm F m0 + BitVec.ofNat 64 o) n (frm F m0 + BitVec.ofNat 64 o') :=
  ⟨fun _ hp ↦ .inl (hf.frm_wr hn hp), fun _ h1 h2 ↦ hf.frm_off (by omega) h2 (.inr (by omega))⟩

omit [Kraken.Labels] in
/-- A byte that is `0`. -/
theorem byte0 {d : DataMem} (h : WordAt d a 1 0) : d.get? a = some 0 := by
  have := h.byte (i := 0) (by decide)
  simpa using this

/-- **A string in the frame** that ends in the zero byte at `o + n`, at a call. -/
theorem frm_cstr (hf : Fn rt S F σ0 [] (wsF out) rsI m0)
    (hM : Md rt S F σ0 [] (wsF out) σ0.live m0 pu cs 0 σ L kr m) (hS : F + S' ≤ S) (h8 : 8 ≤ o) (hn : o + n + 1 ≤ F + 8)
    (hz : WordAt m.dmem (frm F m0 + BitVec.ofNat 64 (o + n)) 1 0) : CStrAt σ S' m (frm F m0 + BitVec.ofNat 64 o) :=
  ⟨n, (hf.frm_out hM.body (hM.rsp.trans (BitVec.add_zero _)) hS h8 (by omega)).1.1, by
    rw [addr_add]
    exact byte0 hz⟩

/-- A word of the frame above a call's return address, through the walk to the call. -/
theorem frm_above {v : Nat} (hf : Fn rt S F σ0 [] (wsF out) rsI m0) (hF : 8 ≤ F)
    (hB : Body rt σ0 [] (Wr S (wsF out) m0) σ0.live m0 σ L m) (hw : Wins L wins)
    (hs : SameOutside m.dmem m1.dmem (InLim (env F (wsF out) wins rsI m0 vars ret m) [(0, 0, 8)])) (h8 : 8 ≤ o)
    (hn : o + n ≤ F + 8) (hv : WordAt m.dmem (frm F m0 + BitVec.ofNat 64 o) n v) :
    WordAt m1.dmem (frm F m0 + BitVec.ofNat 64 o) n v := by
  refine hf.keep hB hw (lim := [(0, 0, 8)]) ⟨⟨_, rfl, Nat.ble_eq_true_of_le hF⟩, trivial⟩ hs ?_ hn hv
  simp only [limLow, List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true, Nat.ble_eq]
  exact .inr h8

end

section
variable [Host] {rt : Runtime} {S F S0 : Nat} {σ0 σ : RtState} {L wins : List Blk} {m0 : MachineData}
  {out : Option Blk} {pu : List (Reg64 × Nat)} {cs : List Reg64} {kr : List (Reg64 × BitVec 64)} {a : BitVec 64}

/-- **The call of `__errno_location`** at a state of the body, and the thread's `errno` for the walk after it. -/
theorem Md.errno {b : Nat} (herr : ErrnoLocationSpec rt S0 a) (hf : Fn rt S F σ0 [] (wsF out) rsI m0)
    {st : MachineState}
    (hM : Md rt S F σ0 [] (wsF out) σ0.live m0 pu cs 0 σ L kr st.data) (hpc : st.pc = Kraken.label! "__errno_location")
    (hS : F + S0 ≤ S) (h16 : F % 16 = 0) (hw : Wins L wins) (hb : puOk b F pu = true)
    (hc : (cs.all fun r ↦ calleeSaved r) = true) (hk : (kr.all fun q ↦ calleeSaved q.1) = true) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf st.data ∧
      Md rt S F σ0 [] (wsF out) σ0.live m0 pu cs 8 σ L kr st'.data ∧ reg st'.data .rax = a ∧
      ErrCell σ0 [] m0 wins st'.data a) st :=
  (errno_call herr hpc (hM.callOk hf hS h16 (tk := []) (L' := L) (.refl _)).1).mono fun _ ⟨h1, h2, ef, h3, h4⟩ ↦
    have hM2 := hM.call hf ef h2 hS (L' := L) (.refl _) (fun _ hp ↦ hp.elim) (fun _ _ _ hp ↦ hp) (b := b) hb hc hk
    ⟨h1, hM2, h3, .of_owned hM2.body hw h4⟩

end

end

end ProverAsm.Runtime.Topo.Stat
