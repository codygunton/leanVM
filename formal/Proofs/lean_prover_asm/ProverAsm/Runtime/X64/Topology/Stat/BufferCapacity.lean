module

public import ProverAsm.Runtime.X64.Topology.Stops
public import ProverAsm.Runtime.X64.Topology.Stat.Io
public meta import ProverAsm.Runtime.X64.Topology.Stat.State
public import Bridge.ProverX64V3Clmul.Code.Runtime.BufferCapacity
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.BufferCapacity
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
import all Kraken.X64.Semantics

/-!
# `buffer_capacity_required` meets its contract

It asks for the file's size with `try_statx` on the empty path, or with `fstat64`, and for its position with `lseek64`.
An error gives `None`. The size and the position are not stated.

## The walks

The frame is 208 bytes, the attributes at `8`. The cuts are the calls' returns, `12`, `30`, `41`, `50` and `61`; `36`,
the call of `lseek64`, and `59`, `fstat64`'s error; `69`, an error in RCX, and `72`, its tag, which is `2`.
-/

namespace ProverAsm.Runtime.Topo.Stat.BufferCapacity

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Spawn (Fn env Wins LimIn frm Wr ptr_frm frm_top wins_nil at0)
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)
open ProverX64V3Clmul.Runtime.BufferCapacity (code jumpTargets)

@[expose] public section

/-- The body's registers. -/
def body : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .ptr 0 200)]

/-- `try_statx`'s tag `t`, and its error. -/
def tagK (t : Nat) : List Write := [⟨0, 8, 8, .lit t⟩]
@[inherit_doc tagK]
def tagE : List Write := [⟨0, 8, 8, .lit 2⟩, ⟨0, 16, 8, .var 1⟩]

end

set_option Elab.async false

sym_walk wEntry := run code jumpTargets [] 0 (stS 208 [] [] [(.rsp, .ptr 0 208)])
sym_walk w12n := run code jumpTargets [] 12 (stS 208 [] [] body [] (tagK 18446744073709551615))
sym_walk w12a := run code jumpTargets [36] 12 (stS 208 [] [] body [] (tagK 1))
sym_walk w12e := run code jumpTargets [69] 12 (stS 208 [] [] body [] tagE)
sym_walk w30 := run code jumpTargets [36, 59] 30 (stS 208 [] [] body)
sym_walk w36 := run code jumpTargets [] 36 (stS 208 [] [] body)
sym_walk w41 := run code jumpTargets [] 41 (stS 208 [] [] body)
sym_walk w50 := run code jumpTargets [] 50 (stS 208 [] [] body)
sym_walk w59 := run code jumpTargets [] 59 (stS 208 [] [] body)
sym_walk w61 := run code jumpTargets [69] 61 (stS 208 [] [] (body ++ [(.rax, .ptr 16 0)]) [] [] true)
sym_walk w69 := run code jumpTargets [72] 69 (stS 208 [] [] body)
sym_walk w72 := run code jumpTargets [] 72 (stS 208 [] [] (body ++ [(.rsi, .lit 2)]))

@[expose] public section

/-- The pushed registers, and the callee-saved ones the code leaves alone. -/
def pu : List (Reg64 × Nat) := [(.rbx, 184), (.r14, 192), (.rbp, 200)]
@[inherit_doc pu]
def cs : List Reg64 := [.r12, .r13, .r15]

/-- What the registers hold through the body. -/
def kr0 (m0 : MachineData) : List (Reg64 × BitVec 64) := [(.rbp, frm 208 m0 + BitVec.ofNat 64 200)]

/-- **A state of the body.** -/
abbrev M [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (d : Nat) (σ : RtState)
    (m : MachineData) : Prop :=
  Md rt S 208 σ0 [] (wsF none) σ0.live m0 pu cs d σ [] (kr0 m0) m

/-- What the function's run reaches. -/
def Goal [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ ∃ σ',
    Eff rt S σ0 σ' IoG [] [] m0 st.data ∧ (reg st.data .rax).toNat ≤ 1) ∨ TopoOut st

/-- A flag as `setcc` leaves it in a cleared register. -/
def flagS (c : SBool) : Sym := .bin .merge .W8 (.lit 0) (.ite c (.lit 1) (.lit 0))

end

public section

section
variable [Host] {rt : Runtime} {S S0 : Nat} {σ0 σ : RtState} {tb : BitVec 64} {m0 m m1 : MachineData}
  {ret a b : BitVec 64} {e : Option (BitVec 64)}

theorem no_out : ∀ o ∈ (none : Option Blk), OutN σ0 S tb m0 o.1 o.2 := fun _ ho ↦ nomatch ho

theorem fn_ok (h : IoOk rt S σ0 tb [] m0) (hS : 208 ≤ S) : Fn rt S 208 σ0 [] (wsF none) rsI m0 :=
  io_fn h (fun _ ho ↦ nomatch ho) hS

/-- The body's registers, as a walk has them. -/
theorem body_ok (hM : M rt S σ0 m0 8 σ m) :
    AllOf (fun q ↦ m.regs.get64 q.1 = q.2.eval (EI 208 none none e m0 a b ret m)) body :=
  ⟨hM.rsp.trans (ptr_frm 8).symm, hM.kr.1.trans (ptr_frm 200).symm, trivial⟩

theorem flag_le {E : Env} {c : SBool} : ((flagS c).eval E).toNat ≤ 1 := by
  unfold flagS
  simp only [Sym.eval]
  split <;> decide +kernel

/-- **The empty path** at a call. -/
theorem empty_ok (h : IoOk rt S σ0 tb [] m0) (hf : Fn rt S 208 σ0 [] (wsF none) rsI m0) (hM : M rt S σ0 m0 0 σ m)
    (hS : 208 + S0 ≤ S) : CStrAt σ S0 m (Kraken.label! emptyPath).toBitVec := by
  have hr : ((Kraken.label! emptyPath).toBitVec, 1) ∈ rsI := by simp [rsI]
  have h1 := (io_img h).2.2.2.2.2.2.2.2.2.2.2.2.1 (emptyPath, [0]) (by simp [topoStrings, emptyPath])
  have h2 : m0.dmem.get? ((Kraken.label! emptyPath).toBitVec + BitVec.ofNat 64 0) = some 0 := h1 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h2
  have h3 := hf.rs_word hM.body hr (o := 0) (n := 1) (by simp) (at0 (word1 (x := 0#64) (by decide) h2))
  exact ⟨0, hM.body.callerBytes hf.pre (hM.rsp.trans (BitVec.add_zero _)) hS (hf.rs _ hr).1 fun _ _ ↦ not_inBlks_nil,
    byte0 h3⟩

end

section
variable [Host] {rt : Runtime} {S S0 k : Nat} {σ0 σ : RtState} {tb : BitVec 64} {m0 m : MachineData}
  {ret a b c v : BitVec 64} {e : Option (BitVec 64)} {st : MachineState}

theorem lim8 {h : Nat} (hh : h ≤ 208 := by decide) : LimIn ((frm 208 m0, 208) :: (wsF none ++ [])) [(0, 0, h)] :=
  ⟨⟨_, rfl, Nat.ble_eq_true_of_le hh⟩, trivial⟩

theorem limO : LimIn ((frm 208 m0, 208) :: (wsF none ++ [])) [(1, 0, 8)] := ⟨⟨_, rfl, rfl⟩, trivial⟩

/-- **A return leaf.** -/
theorem ret_leaf (hf : Fn rt S 208 σ0 [] (wsF none) rsI m0) (hM : M rt S σ0 m0 8 σ m) {Sy : SState}
    (hm : Match (EI 208 none none e m0 a b ret m) Sy st.data)
    (hB : Body rt σ0 [] (Wr S (wsF none) m0) σ0.live m0 σ [] st.data)
    (hpc : st.pc = Int64.ofBitVec ((Sym.load 0 208 8).eval (EI 208 none none e m0 a b ret m)))
    (hd : Sy.reg .rsp = some (.ptr 0 216)) (hpo : HashSet.poppedOk pu Sy = true) (hc : HashSet.keepsAll cs Sy = true)
    (hr : (reg st.data .rax).toNat ≤ 1) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  obtain ⟨h1, h2, h3⟩ := hM.retn hf hm hB (.refl _) (.refl _) (fun p hp ↦ ws_io hp) hpc hd hpo hc
    (by decide +kernel)
  exact .done _ (.inl ⟨h1, h2, σ, h3, hr⟩)

/-- A state of the body from a leaf. -/
theorem leaf {d : Nat} (hf : Fn rt S 208 σ0 [] (wsF none) rsI m0) (hM : M rt S σ0 m0 8 σ m) {Sy : SState}
    {lim : List (Nat × Nat × Nat)} (hm : Match (EI 208 none none e m0 a b ret m) Sy st.data)
    (hB : Body rt σ0 [] (Wr S (wsF none) m0) σ0.live m0 σ [] st.data)
    (hs : SameOutside m.dmem st.data.dmem (InLim (EL 208 none none m0 a b ret m) lim))
    (hl : LimIn ((frm 208 m0, 208) :: (wsF none ++ [])) lim) (ho : Spawn.limLow 184 lim = true)
    (h1 : Sy.reg .rsp = some (.ptr 0 (d : Int))) (h2 : Sy.reg .rbp = some (.ptr 0 200))
    (hc : HashSet.keepsAll cs Sy = true) : M rt S σ0 m0 d σ st.data :=
  hM.leaf hf wins_nil hm hB hs hl (b := 184) ho rfl h1 hc ⟨(hm.regs .rbp _ h2).trans (ptr_frm 200), trivial⟩

/-- **An error in RCX**, a code: nothing to drop. -/
theorem from69 (hp : NativeRustcX64.Placed code k) (h : IoOk rt S σ0 tb [] m0) (hS : 208 ≤ S) (hpc : st.pc = Host.addrOf (k + 69))
    (hM : M rt S σ0 m0 8 σ st.data) (hv : (reg st.data .rcx).toNat % 4 = 2) :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hf := fn_ok h hS
  refine walkI h hf hp hM.body none wins_nil (Lb := Lb) (Rf := Rf) (tp := tp) none (fun _ hx ↦ nomatch hx) 0 0 0 w69 hpc rfl (body_ok hM) trivial trivial
    [(0, 0, 8)] lim8 (by decide +kernel) ⟨fun st' hh hB hs _ ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc'⟩ := hh
  dsimp only at hm hpc'
  have hM1 : M rt S σ0 m0 8 σ st'.data := leaf hf hM hm hB hs lim8 rfl rfl rfl (by decide +kernel)
  have hsi : reg st'.data .rsi = BitVec.ofNat 64 2 := BitVec.eq_of_toNat_eq
    ((congrArg BitVec.toNat (hm.regs .rsi (.bin .and .W32 (.un .trunc .W32 (.reg .rcx)) (.lit 3)) rfl)).trans
      (and3.trans hv))
  refine walkI h hf hp hM1.body none wins_nil none (fun _ hx ↦ nomatch hx) 0 0 0 w72 hpc' rfl
    (allOf_append (body_ok hM1) ⟨hsi, trivial⟩) trivial trivial [(0, 0, 8)] lim8 (by decide +kernel)
    ⟨fun st2 hh2 hB2 _ _ ↦ ?_, trivial⟩
  obtain ⟨hm2, -, hpc2⟩ := hh2
  dsimp only at hm2 hpc2
  exact ret_leaf hf hM1 hm2 hB2 hpc2 rfl (by decide +kernel) (by decide +kernel)
    (by rw [show reg st2.data .rax = _ from hm2.regs .rax (.lit 0) rfl, lit_nat (by decide)]; exact Nat.zero_le _)

/-- **`fstat64`'s error.** -/
theorem from59 (hp : NativeRustcX64.Placed code k) (herr : ErrnoLocationSpec rt S0 c) (h : IoOk rt S σ0 tb [] m0) (hS : 208 + S0 ≤ S)
    (hpc : st.pc = Host.addrOf (k + 59)) (hM : M rt S σ0 m0 8 σ st.data) :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hS' : 208 ≤ S := by omega
  have hf := fn_ok h hS'
  refine walkI h hf hp hM.body none wins_nil (Lb := Lb) (Rf := Rf) (tp := tp) none (fun _ hx ↦ nomatch hx) 0 0 61 w59 hpc rfl (body_ok hM) trivial
    trivial
    [(0, 0, 8)] lim8 (by decide +kernel) ⟨fun st' hh hB hs _ ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc'⟩ := hh
  dsimp only at hm hpc'
  refine Eventually.bind ((leaf (d := 0) hf hM hm hB hs lim8 rfl rfl rfl (by decide +kernel)).errno herr hf hpc'.1 hS
    (by decide) wins_nil (b := 184) rfl rfl rfl) fun st2 ⟨h1, hM2, hax, hc⟩ ↦ ?_
  refine walkI h hf hp hM2.body none wins_nil (some c) (fun x hx ↦ by cases hx; exact hc) 0 0 0 w61 (h1.trans hpc'.2)
    rfl
    (allOf_append (body_ok hM2) ⟨hax.trans (BitVec.add_zero _).symm, trivial⟩) trivial trivial [(1, 0, 8)] limO
    (by decide +kernel) ⟨fun st3 hh3 hB3 hs3 _ ↦ ?_, fun st3 hh3 hB3 hs3 _ ↦ ?_, trivial⟩ <;>
    obtain ⟨hm3, -, hpc3⟩ := hh3 <;> dsimp only at hm3 hpc3 <;>
    exact from69 hp h hS' hpc3 (leaf hf hM2 hm3 hB3 hs3 limO rfl rfl rfl (by decide +kernel))
      ((congrArg (fun x : BitVec 64 ↦ x.toNat % 4) (hm3.regs .rcx (errOf 16) rfl)).trans os_code)

/-- **The call of `lseek64`.** -/
theorem from36 (hp : NativeRustcX64.Placed code k) (herr : ErrnoLocationSpec rt S0 c) (hls : Lseek64Spec rt S0)
    (h : IoOk rt S σ0 tb [] m0) (hS : 208 + S0 ≤ S) (hpc : st.pc = Host.addrOf (k + 36))
    (hM : M rt S σ0 m0 8 σ st.data) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hS' : 208 ≤ S := by omega
  have hf := fn_ok h hS'
  refine walkI h hf hp hM.body none wins_nil (Lb := Lb) (Rf := Rf) (tp := tp) none (fun _ hx ↦ nomatch hx) 0 0 41 w36 hpc rfl (body_ok hM) trivial
    trivial
    [(0, 0, 8)] lim8 (by decide +kernel) ⟨fun st' hh hB hs _ ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc'⟩ := hh
  dsimp only at hm hpc'
  have hM1 : M rt S σ0 m0 0 σ st'.data := leaf hf hM hm hB hs lim8 rfl rfl rfl (by decide +kernel)
  refine CallSpec.go (hls σ) hpc'.1 (hM1.callOk hf hS (by decide) (tk := []) (L' := []) (.refl _)).1 (fun _ ↦ .inr)
    fun st2 ⟨h1, h2, h3⟩ ↦ ?_
  obtain ⟨σ1, ef⟩ := of_once h3
  have hM2 : M rt S σ0 m0 8 σ1 st2.data := hM1.call hf ef h2 hS (L' := []) (.refl _) (fun _ h ↦ h.elim)
    (fun _ _ _ h ↦ h) (b := 184) rfl rfl rfl
  refine walkI h hf hp hM2.body none wins_nil none (fun _ hx ↦ nomatch hx) 0 0 50 w41 (h1.trans hpc'.2) rfl
    (body_ok hM2)
    trivial trivial [(0, 0, 8)] lim8 (by decide +kernel)
    ⟨fun st3 hh3 hB3 hs3 _ ↦ ?_, fun st3 hh3 hB3 _ _ ↦ ?_, trivial⟩ <;> obtain ⟨hm3, -, hpc3⟩ := hh3 <;>
    dsimp only at hm3 hpc3
  · -- Its error, which the code drops.
    refine Eventually.bind ((leaf (d := 0) hf hM2 hm3 hB3 hs3 lim8 rfl rfl rfl (by decide +kernel)).errno herr hf
      hpc3.1 hS (by decide) wins_nil (b := 184) rfl rfl rfl) fun st4 ⟨j1, hM4, _, _⟩ ↦ ?_
    refine walkI h hf hp hM4.body none wins_nil none (fun _ hx ↦ nomatch hx) 0 0 0 w50 (j1.trans hpc3.2) rfl
      (body_ok hM4) trivial trivial [(1, 0, 8)] limO (by decide +kernel)
      ⟨fun st5 hh5 hB5 _ _ ↦ ?_, fun st5 hh5 hB5 _ _ ↦ ?_, trivial⟩ <;>
      obtain ⟨hm5, -, hpc5⟩ := hh5 <;> dsimp only at hm5 hpc5 <;>
      exact ret_leaf hf hM4 hm5 hB5 hpc5 rfl (by decide +kernel) (by decide +kernel)
        (by rw [show reg st5.data .rax = _ from hm5.regs .rax (flagS _) rfl]; exact flag_le)
  · exact ret_leaf hf hM2 hm3 hB3 hpc3 rfl (by decide +kernel) (by decide +kernel)
      (by rw [show reg st3.data .rax = _ from hm3.regs .rax (flagS _) rfl]; exact flag_le)

/-- `try_statx`'s result in the frame. -/
def Got [Host] (m0 : MachineData) (d : DataMem) : Prop :=
  WordAt d (frm 208 m0 + BitVec.ofNat 64 8) 8 (2 ^ 64 - 1) ∨ WordAt d (frm 208 m0 + BitVec.ofNat 64 8) 8 1 ∨
    (WordAt d (frm 208 m0 + BitVec.ofNat 64 8) 8 2 ∧
      ∃ v, OsErr d v ∧ WordAt d (frm 208 m0 + BitVec.ofNat 64 16) 8 v.toNat)

/-- **After `try_statx`.** -/
theorem from12 (hp : NativeRustcX64.Placed code k) (herr : ErrnoLocationSpec rt S0 c) (hfs : Fstat64Spec rt S0)
    (hls : Lseek64Spec rt S0) (h : IoOk rt S σ0 tb [] m0) (hS : 208 + S0 ≤ S) (hpc : st.pc = Host.addrOf (k + 12))
    (hM : M rt S σ0 m0 8 σ st.data) (hr : Got m0 st.data.dmem) :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hS' : 208 ≤ S := by omega
  have hf := fn_ok h hS'
  rcases hr with hr | hr | ⟨hr, v, hv, hr8⟩
  · -- The kernel does not have `statx`.
    refine walkI h hf hp hM.body none wins_nil (Lb := Lb) (Rf := Rf) (tp := tp) none (fun _ hx ↦ nomatch hx) 0 0 30 w12n hpc rfl (body_ok hM) trivial
      ⟨⟨_, _, rfl, rfl, by rw [lit_nat (by decide)]; exact hr⟩, trivial⟩ [(0, 0, 184)] lim8 (by decide +kernel)
      ⟨fun st' hh hB hs _ ↦ ?_, trivial⟩
    obtain ⟨hm, -, hpc'⟩ := hh
    dsimp only at hm hpc'
    have hM1 : M rt S σ0 m0 0 σ st'.data := leaf hf hM hm hB hs lim8 rfl rfl rfl (by decide +kernel)
    have hsi : reg st'.data .rsi = frm 208 m0 + BitVec.ofNat 64 8 := (hm.regs .rsi (.ptr 0 8) rfl).trans (ptr_frm 8)
    have hbuf := (hf.frm_out hM1.body (hM1.rsp.trans (BitVec.add_zero _)) hS (o := 8) (n := 144) (by decide)
      (by decide)).1
    refine CallSpec.go (hfs σ) hpc'.1 ⟨(hM1.callOk hf hS (by decide) (tk := []) (L' := []) (.refl _)).1,
      by rw [hsi]; exact hbuf.1, by rw [hsi]; exact hbuf.2⟩ (fun _ ↦ .inr) fun st2 ⟨h1, h2, h3⟩ ↦ ?_
    obtain ⟨σ1, ef⟩ := of_once h3
    rw [hsi] at ef
    obtain ⟨g1, g2⟩ := frm_g0 (L := []) (b := 184) (o := 8) (n := 144) hf (by decide) (by decide)
    have hM2 : M rt S σ0 m0 8 σ1 st2.data := hM1.call hf ef h2 hS (L' := []) (.refl _) g1 g2 (b := 184) rfl rfl rfl
    refine walkI h hf hp hM2.body none wins_nil none (fun _ hx ↦ nomatch hx) 0 0 0 w30 (h1.trans hpc'.2) rfl
      (body_ok hM2) trivial trivial [(0, 0, 8)] lim8 (by decide +kernel)
      ⟨fun st3 hh3 hB3 hs3 _ ↦ ?_, fun st3 hh3 hB3 hs3 _ ↦ ?_, trivial⟩ <;> obtain ⟨hm3, -, hpc3⟩ := hh3 <;>
      dsimp only at hm3 hpc3
    · exact from59 hp herr h hS hpc3 (leaf hf hM2 hm3 hB3 hs3 lim8 rfl rfl rfl (by decide +kernel))
    · exact from36 hp herr hls h hS hpc3 (leaf hf hM2 hm3 hB3 hs3 lim8 rfl rfl rfl (by decide +kernel))
  · refine walkI h hf hp hM.body none wins_nil none (fun _ hx ↦ nomatch hx) 0 0 0 w12a hpc rfl (body_ok hM) trivial
      ⟨⟨_, _, rfl, rfl, by rw [lit_nat (by decide)]; exact hr⟩, trivial⟩ [(0, 0, 8)] lim8 (by decide +kernel)
      ⟨fun st' hh hB hs _ ↦ ?_, trivial⟩
    obtain ⟨hm, -, hpc'⟩ := hh
    dsimp only at hm hpc'
    exact from36 hp herr hls h hS hpc' (leaf hf hM hm hB hs lim8 rfl rfl rfl (by decide +kernel))
  · refine walkI h hf hp hM.body none wins_nil none (fun _ hx ↦ nomatch hx) v 0 0 w12e hpc rfl (body_ok hM) trivial
      ⟨⟨_, _, rfl, rfl, by rw [lit_nat (by decide)]; exact hr⟩, ⟨_, v, rfl, rfl, hr8⟩, trivial⟩ [(0, 0, 8)] lim8
      (by decide +kernel) ⟨fun st' hh hB hs _ ↦ ?_, trivial⟩
    obtain ⟨hm, -, hpc'⟩ := hh
    dsimp only at hm hpc'
    exact from69 hp h hS' hpc' (leaf hf hM hm hB hs lim8 rfl rfl rfl (by decide +kernel))
      ((congrArg (fun x : BitVec 64 ↦ x.toNat % 4) (hm.regs .rcx (.var 1) rfl)).trans hv.1)

/-- **`buffer_capacity_required` meets its contract**, with 208 bytes of stack besides its calls' `S0`. -/
theorem buffer_capacity_spec (hp : NativeRustcX64.Placed code k) (hts : TryStatxOsSpec rt S0 tb) (herr : ErrnoLocationSpec rt S0 c)
    (hfs : Fstat64Spec rt S0) (hls : Lseek64Spec rt S0) (hS : 208 + S0 ≤ S) : BufferCapacitySpec rt S tb := by
  rintro σ0 m0 h
  rw [show Kraken.label! bufferCapacityLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  have hf := fn_ok h (show 208 ≤ S by omega)
  have hB0 : Body rt σ0 [] (Wr S (wsF none) m0) σ0.live m0 σ0 [] m0 := Body.start hf.pre (.refl _)
  refine walkI (st := ⟨m0, Host.addrOf (k + 0)⟩) h hf hp hB0 none wins_nil none (fun _ hx ↦ nomatch hx) 0 0 12 wEntry
    rfl
    rfl ⟨((ptr_frm 208).trans (frm_top 208 m0)).symm, trivial⟩ trivial trivial [(0, 0, 208)] lim8 (by decide +kernel)
    ⟨fun st' hh hB hs _ ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc'⟩ := hh
  dsimp only at hm hpc'
  have hM1 : M rt S σ0 m0 0 σ0 st'.data := Md.start hf hB0 wins_nil h.1.1.2.1 hm hB hs lim8 rfl rfl (by decide +kernel)
    (by decide +kernel) ⟨(hm.regs .rbp (.ptr 0 200) rfl).trans (ptr_frm 200), trivial⟩
  have hdi : reg st'.data .rdi = frm 208 m0 + BitVec.ofNat 64 8 := (hm.regs .rdi (.ptr 0 8) rfl).trans (ptr_frm 8)
  have hdx : reg st'.data .rdx = (Kraken.label! emptyPath).toBitVec := hm.regs .rdx (.label emptyPath) rfl
  refine Eventually.bind (TopoOrOut.call (hts σ0) hpc'.1
    ⟨hM1.io h (fun _ hp ↦ wsF_named (S := S) (σ0 := σ0) (m0 := m0) no_out hp) hf hS (by decide),
      by rw [hdi]; exact frm_outN h hf hM1 hS (by decide) (by decide), by rw [hdx]; exact empty_ok h hf hM1 hS⟩)
    fun st2 hc ↦ ?_
  rcases hc with ⟨h1, h2, σ1, ef, hr⟩ | hc
  rotate_left
  · exact .done _ (.inr hc)
  rw [hdi] at ef hr
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add] at hr
  obtain ⟨g1, g2⟩ := frm_g (L := []) (b := 184) (o := 8) (n := 176) hf (by decide) (by decide)
  exact from12 hp herr hfs hls h hS (h1.trans hpc'.2)
    (hM1.call hf ef h2 hS (L' := []) (.refl _) g1 g2 (b := 184) rfl rfl rfl) hr

#guard_axioms buffer_capacity_spec

end

end

end ProverAsm.Runtime.Topo.Stat.BufferCapacity
