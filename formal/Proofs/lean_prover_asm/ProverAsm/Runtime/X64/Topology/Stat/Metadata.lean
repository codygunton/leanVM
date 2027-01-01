module

public import ProverAsm.Runtime.X64.Topology.Stops
public import ProverAsm.Runtime.X64.Topology.Stat.Io
public import ProverAsm.Runtime.X64.Topology.Stat.MetadataScan
public meta import ProverAsm.Runtime.X64.Topology.Stat.MetadataScan
public meta import ProverAsm.Runtime.X64.Topology.Stat.State
public import Bridge.ProverX64V3Clmul.Code.Runtime.FsMetadata
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.FsMetadata
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
import all Kraken.X64.Semantics

/-!
# `metadata` meets its contract

A path of 384 bytes or more goes to `run_with_cstr_allocating`, a tail call. A shorter one is copied to the frame with a
zero byte after it (`store`) and searched for an earlier one (`scan`). Then the code calls `try_statx`, and `stat64`
where the kernel does not have `statx`.

## The walks

The frame is 608 bytes: the copy at `8`, `try_statx`'s result or `stat64`'s buffer at `392`. The cuts are the calls'
returns, `15`, `89`, `128` and `144`, the byte stored at `15`, the search (`16` to `84` or `104`).
-/

namespace ProverAsm.Runtime.Topo.Stat.Metadata

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverAsm.Runtime.Spawn (Fn env Wins LimIn frm Wr ptr_frm frm_top wins_nil)
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff stackOk_mapped)
open ProverX64V3Clmul.Runtime.FsMetadata (code jumpTargets)

@[expose] public section

/-- The body's registers. -/
def body : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .ptr 0 600), (.rbx, .ptr 1 0)]

/-- `try_statx`'s tag `t`. -/
def tagK (t : Nat) : List Write := [⟨0, 392, 8, .lit t⟩]

/-- Its error. -/
def errK : List Write := [⟨0, 392, 8, .lit 2⟩, ⟨0, 400, 8, .var 1⟩]

/-- The byte after the copy: a region of its own. -/
def storeS : SState := { init [1] [] [] [] [(atS .r14, 0, 0)] with roRegions := [] }

end

set_option Elab.async false

sym_walk wEntry := run code jumpTargets [] 0 (stS 608 [176] [] [(.rsp, .ptr 0 608), (.rdi, .ptr 1 0)])
sym_walk w15 := run code jumpTargets [16] 15 storeS
sym_walk w84 := run code jumpTargets [] 84 (stS 608 [176] [] body)
sym_walk w89n := run code jumpTargets [] 89 (stS 608 [176] [] body [] (tagK 18446744073709551615))
sym_walk w89a := run code jumpTargets [] 89 (stS 608 [176] [] body [] (tagK 1))
sym_walk w89e := run code jumpTargets [] 89 (stS 608 [176] [] body [] errK)
sym_walk w128 := run code jumpTargets [] 128 (stS 608 [176] [] body)
sym_walk w144 := run code jumpTargets [] 144 (stS 608 [176] [] (body ++ [(.rax, .ptr 17 0)]) [] [] true)
sym_walk w104 := run code jumpTargets [] 104 (stS 608 [176] [] body)

@[expose] public section

/-- The result. -/
abbrev ou (m0 : MachineData) : Option Blk := some (reg m0 .rdi, 176)

/-- The pushed registers, and the callee-saved ones the code leaves alone. -/
def pu : List (Reg64 × Nat) := [(.rbx, 576), (.r14, 584), (.r15, 592), (.rbp, 600)]
@[inherit_doc pu]
def cs : List Reg64 := [.r12, .r13]

/-- What the registers hold through the body. -/
def kr0 (m0 : MachineData) : List (Reg64 × BitVec 64) :=
  [(.rbp, frm 608 m0 + BitVec.ofNat 64 600), (.rbx, reg m0 .rdi)]

/-- The registers of the copy. -/
def krc (m0 : MachineData) : List (Reg64 × BitVec 64) :=
  [(.r14, reg m0 .rdx), (.r15, frm 608 m0 + BitVec.ofNat 64 8)]

/-- **A state of the body.** -/
abbrev M [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (d : Nat) (σ : RtState)
    (kr : List (Reg64 × BitVec 64)) (m : MachineData) : Prop :=
  Md rt S 608 σ0 [] (wsF (ou m0)) σ0.live m0 pu cs d σ [] (kr0 m0 ++ kr) m

/-- The number of bytes of the path. -/
abbrev len (m0 : MachineData) : Nat := (reg m0 .rdx).toNat

/-- The copy ends in a zero byte. -/
def Zb (m0 m : MachineData) : Prop := WordAt m.dmem (frm 608 m0 + BitVec.ofNat 64 (8 + len m0)) 1 0

/-- What the function's run reaches. -/
def Goal [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ AttrPost rt S σ0 m0 st.data) ∨ TopoOut st

end

public section

section
variable [Host] {rt : Runtime} {S S0 : Nat} {σ0 σ : RtState} {tb : BitVec 64} {m0 m m1 : MachineData}
  {kr : List (Reg64 × BitVec 64)} {ret a b : BitVec 64} {e : Option (BitVec 64)}

theorem outs (h : AttrPre rt S σ0 tb m0) : ∀ o ∈ ou m0, OutN σ0 S tb m0 o.1 o.2 := fun o ho ↦ by
  cases ho
  exact h.2.1

theorem fn_ok (h : AttrPre rt S σ0 tb m0) (hS : 608 ≤ S) : Fn rt S 608 σ0 [] (wsF (ou m0)) rsI m0 :=
  io_fn h.1 (fun o ho ↦ ⟨outs h o ho, by cases ho; exact Nat.zero_lt_succ _⟩) hS

/-- The body's registers, as a walk has them. -/
theorem body_ok (hM : M rt S σ0 m0 8 σ kr m) :
    AllOf (fun q ↦ m.regs.get64 q.1 = q.2.eval (EI 608 (ou m0) none e m0 a b ret m)) body :=
  ⟨hM.rsp.trans (ptr_frm 8).symm, hM.kr.1.trans (ptr_frm 600).symm, hM.kr.2.1.trans (BitVec.add_zero _).symm, trivial⟩

/-- The constant of the search. -/
theorem pool_ok (h : AttrPre rt S σ0 tb m0) : CallerBytes σ0 S m0 poolA 16 ∧ poolA.toNat % 16 = 0 :=
  ⟨(io_img_rs h.1 (List.mem_append_right _ (List.mem_map.mpr ⟨(pool, 16), List.mem_append_right _ (by
    simp [topoImageCallees, pool]), rfl⟩)) (Nat.zero_lt_succ _)).1, (io_img h.1).2.2.2.2.1 pool
      (by simp [topoAligned16, pool])⟩

/-- `OS_FUNCTIONS` is mapped. -/
theorem os_map (h : AttrPre rt S σ0 tb m0) (hM : M rt S σ0 m0 8 σ kr m) : Mapped m.dmem osF 8 :=
  fun i hi ↦ hM.body.kept _ (not_zone (io_ws h.1).1.1 (fun _ _ ↦ not_inBlks_nil) i hi) ((io_ws h.1).1.1.1 i hi)

end

section
variable [Host] {rt : Runtime} {S S0 k : Nat} {σ0 σ : RtState} {tb : BitVec 64} {m0 m : MachineData}
  {kr : List (Reg64 × BitVec 64)} {ret a b c v : BitVec 64} {e : Option (BitVec 64)} {st : MachineState}

/-- What a walk with a result writes. -/
theorem lim_ok : LimIn ((frm 608 m0, 608) :: (wsF (ou m0) ++ [])) [(0, 0, 8), (1, 0, 176), (2, 0, 8)] :=
  ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, trivial⟩

/-- **A return leaf.** -/
theorem ret_leaf (hf : Fn rt S 608 σ0 [] (wsF (ou m0)) rsI m0) (hM : M rt S σ0 m0 8 σ kr m) {Sy : SState}
    (hm : Match (EI 608 (ou m0) none e m0 a b ret m) Sy st.data)
    (hB : Body rt σ0 [] (Wr S (wsF (ou m0)) m0) σ0.live m0 σ [] st.data)
    (hpc : st.pc = Int64.ofBitVec ((Sym.load 0 608 8).eval (EI 608 (ou m0) none e m0 a b ret m)))
    (hd : Sy.reg .rsp = some (.ptr 0 616)) (hpo : HashSet.poppedOk pu Sy = true) (hc : HashSet.keepsAll cs Sy = true)
    (hr : AttrRes st.data.dmem (reg m0 .rdi)) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  obtain ⟨h1, h2, h3⟩ := hM.retn hf hm hB (.refl _) (.refl _) (fun p hp ↦ ws_out hp) hpc hd hpo hc
    (by decide +kernel)
  exact .done _ (.inl ⟨h1, h2, σ, h3, hr⟩)

/-- **A path with a zero byte in it.** -/
theorem from104 (hp : NativeRustcX64.Placed code k) (h : AttrPre rt S σ0 tb m0) (hS : 608 ≤ S) (hpc : st.pc = Host.addrOf (k + 104))
    (hM : M rt S σ0 m0 8 σ kr st.data) : Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hf := fn_ok h hS
  refine walkI h.1 hf hp hM.body none wins_nil (Lb := Lb) (Rf := Rf) (tp := tp) none (fun _ hx ↦ nomatch hx) 0 0 0 w104 hpc rfl (body_ok hM) trivial
    trivial [(0, 0, 8), (1, 0, 176), (2, 0, 8)] lim_ok (by decide +kernel) ⟨fun st' hh hB _ _ ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc'⟩ := hh
  dsimp only at hm hpc'
  exact ret_leaf hf hM hm hB hpc' rfl (by decide +kernel) (by decide +kernel) (.inr (.inr
    ⟨out_lit hm (r := 1) (sz := 176) rfl (by decide) (by decide) (by decide +kernel), _, .inr rfl,
      out_word hm (r := 1) (sz := 176) (o := 8) rfl (by decide) (.label nulMsgLabel) (by decide +kernel)⟩))

/-- **After `__errno_location`.** -/
theorem from144 (hp : NativeRustcX64.Placed code k) (h : AttrPre rt S σ0 tb m0) (hS : 608 ≤ S) (hpc : st.pc = Host.addrOf (k + 144))
    (hM : M rt S σ0 m0 8 σ kr st.data) (hax : reg st.data .rax = c) (hc : ErrCell σ0 [] m0 [] st.data c) :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hf := fn_ok h hS
  obtain ⟨b1, b2, b3, -⟩ := body_ok (e := some c) (a := 0) (b := 0) (ret := (Host.addrOf (k + 0)).toBitVec) hM
  refine walkI h.1 hf hp hM.body none wins_nil (Lb := Lb) (Rf := Rf) (tp := tp) (some c) (fun x hx ↦ by cases hx; exact hc) 0 0 0 w144 hpc rfl
    ⟨b1, b2, b3, hax.trans (BitVec.add_zero _).symm, trivial⟩ trivial trivial [(0, 0, 8), (1, 0, 176), (2, 0, 8)] lim_ok
    (by decide +kernel) ⟨fun st' hh hB _ _ ↦ ?_, fun st' hh hB _ _ ↦ ?_, trivial⟩ <;> obtain ⟨hm, hcd, hpc'⟩ := hh <;>
    dsimp only at hm hcd hpc'
  · exact ret_leaf hf hM hm hB hpc' rfl (by decide +kernel) (by decide +kernel) (.inr (.inr
      ⟨out_lit hm (r := 1) (sz := 176) rfl (by decide) (by decide) (by decide +kernel), _,
        .inl ⟨os_code, os_word hm (r := 2) rfl (os_map h hM) (.inl (by decide +kernel))⟩,
        out_word hm (r := 1) (sz := 176) (o := 8) rfl (by decide) (errOf 17) (by decide +kernel)⟩))
  · exact ret_leaf hf hM hm hB hpc' rfl (by decide +kernel) (by decide +kernel) (.inr (.inr
      ⟨out_lit hm (r := 1) (sz := 176) rfl (by decide) (by decide) (by decide +kernel), _,
        .inl ⟨os_code, os_word hm (r := 2) rfl (os_map h hM)
          (.inr ⟨by decide +kernel, cond_of hcd (by decide +kernel)⟩)⟩,
        out_word hm (r := 1) (sz := 176) (o := 8) rfl (by decide) (errOf 17) (by decide +kernel)⟩))

/-- The body's registers at a call's leaf. -/
theorem call_leaf (hf : Fn rt S 608 σ0 [] (wsF (ou m0)) rsI m0) (hM : M rt S σ0 m0 8 σ kr m) {Sy : SState}
    {lim : List (Nat × Nat × Nat)} (hm : Match (EI 608 (ou m0) none e m0 a b ret m) Sy st.data)
    (hB : Body rt σ0 [] (Wr S (wsF (ou m0)) m0) σ0.live m0 σ [] st.data)
    (hs : SameOutside m.dmem st.data.dmem (InLim (EL 608 (ou m0) none m0 a b ret m) lim))
    (hl : LimIn ((frm 608 m0, 608) :: (wsF (ou m0) ++ [])) lim) (ho : Spawn.limLow 576 lim = true)
    (h1 : Sy.reg .rsp = some (.ptr 0 0)) (h2 : Sy.reg .rbp = some (.ptr 0 600)) (h3 : Sy.reg .rbx = some (.ptr 1 0))
    (hc : HashSet.keepsAll cs Sy = true) : M rt S σ0 m0 0 σ [] st.data :=
  hM.leaf hf wins_nil hm hB hs hl (b := 576) ho rfl h1 hc ⟨(hm.regs .rbp _ h2).trans (ptr_frm 600),
    (hm.regs .rbx _ h3).trans (BitVec.add_zero _), trivial⟩

/-- **After `stat64`.** -/
theorem from128 (hp : NativeRustcX64.Placed code k) (herr : ErrnoLocationSpec rt S0 c) (h : AttrPre rt S σ0 tb m0) (hS : 608 + S0 ≤ S)
    (hpc : st.pc = Host.addrOf (k + 128)) (hM : M rt S σ0 m0 8 σ kr st.data) :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hS' : 608 ≤ S := by omega
  have hf := fn_ok h hS'
  refine walkI h.1 hf hp hM.body none wins_nil (Lb := Lb) (Rf := Rf) (tp := tp) none (fun _ hx ↦ nomatch hx) 0 0 144 w128 hpc rfl (body_ok hM) trivial
    trivial [(0, 0, 8), (1, 0, 176), (2, 0, 8)] lim_ok (by decide +kernel)
    ⟨fun st' hh hB hs _ ↦ ?_, fun st' hh hB _ _ ↦ ?_, trivial⟩ <;> obtain ⟨hm, -, hpc'⟩ := hh <;>
    dsimp only at hm hpc'
  · have hM1 := call_leaf hf hM hm hB hs lim_ok rfl rfl rfl rfl (by decide +kernel)
    exact Eventually.bind (hM1.errno herr hf hpc'.1 hS (by decide) wins_nil (b := 576) rfl rfl rfl)
      fun st2 ⟨h1, h2, h3, h4⟩ ↦ from144 hp h hS' (h1.trans hpc'.2) h2 h3 h4
  · exact ret_leaf hf hM hm hB hpc' rfl (by decide +kernel) (by decide +kernel)
      (.inl (out_lit hm (r := 1) (sz := 176) rfl (by decide) (by decide) (by decide +kernel)))

/-- `try_statx`'s result in the frame. -/
def Got [Host] (m0 : MachineData) (d : DataMem) : Prop :=
  WordAt d (frm 608 m0 + BitVec.ofNat 64 392) 8 (2 ^ 64 - 1) ∨ WordAt d (frm 608 m0 + BitVec.ofNat 64 392) 8 1 ∨
    (WordAt d (frm 608 m0 + BitVec.ofNat 64 392) 8 2 ∧
      ∃ v, OsErr d v ∧ WordAt d (frm 608 m0 + BitVec.ofNat 64 400) 8 v.toNat)

/-- **After `try_statx`.** -/
theorem from89 (hp : NativeRustcX64.Placed code k) (herr : ErrnoLocationSpec rt S0 c) (hst : Stat64Spec rt S0)
    (h : AttrPre rt S σ0 tb m0) (hn : len m0 < 384) (hS : 608 + S0 ≤ S) (hpc : st.pc = Host.addrOf (k + 89))
    (hM : M rt S σ0 m0 8 σ kr st.data) (hz : Zb m0 st.data) (hr : Got m0 st.data.dmem) :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hS' : 608 ≤ S := by omega
  have hf := fn_ok h hS'
  rcases hr with hr | hr | ⟨hr, v, hv, hr8⟩
  · -- The kernel does not have `statx`.
    refine walkI h.1 hf hp hM.body none wins_nil (Lb := Lb) (Rf := Rf) (tp := tp) none (fun _ hx ↦ nomatch hx) 0 0 128 w89n hpc rfl (body_ok hM) trivial
      ⟨⟨_, _, rfl, rfl, by rw [lit_nat (by decide)]; exact hr⟩, trivial⟩ [(0, 0, 8), (0, 392, 568)]
      ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, trivial⟩ (by decide +kernel) ⟨fun st' hh hB hs _ ↦ ?_, trivial⟩
    obtain ⟨hm, -, hpc'⟩ := hh
    dsimp only at hm hpc'
    have hM1 := call_leaf hf hM hm hB hs ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, trivial⟩ rfl rfl rfl rfl (by decide +kernel)
    have hrsp := hM1.rsp.trans (BitVec.add_zero _)
    -- The copy's last byte is between the two ranges written.
    have hz1 : Zb m0 st'.data := hz.of_agree fun i hi ↦ hs _ fun hq ↦ by
      obtain rfl : i = 0 := by omega
      obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hq
      rw [addr_add, hf.frm_at (by omega)] at h1 h2
      have h3 := hf.frm_toNat
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> cases hb <;> simp only at h1 h2 <;> rw [h3] at h1 h2 <;> omega
    have hdi : reg st'.data .rdi = frm 608 m0 + BitVec.ofNat 64 8 := (hm.regs .rdi (.ptr 0 8) rfl).trans (ptr_frm 8)
    have hsi : reg st'.data .rsi = frm 608 m0 + BitVec.ofNat 64 392 :=
      (hm.regs .rsi (.ptr 0 392) rfl).trans (ptr_frm 392)
    have hbuf := (hf.frm_out hM1.body hrsp hS (o := 392) (n := 144) (by decide) (by decide)).1
    refine CallSpec.go (hst σ) hpc'.1 ⟨(hM1.callOk hf hS (by decide) (tk := []) (L' := []) (.refl _)).1,
      by rw [hdi]; exact frm_cstr hf hM1 hS (by decide) (by omega) hz1, by rw [hsi]; exact hbuf.1,
      by rw [hsi]; exact hbuf.2⟩ (fun _ ↦ .inr) fun st2 ⟨h1, h2, h3⟩ ↦ ?_
    obtain ⟨σ1, ef⟩ := of_once h3
    rw [hsi] at ef
    obtain ⟨g1, g2⟩ := frm_g0 (L := []) (b := 576) (o := 392) (n := 144) hf (by decide) (by decide)
    exact from128 hp herr h hS (h1.trans hpc'.2) (hM1.call hf ef h2 hS (L' := []) (.refl _) g1 g2 (b := 576) rfl rfl
      rfl)
  · refine walkI h.1 hf hp hM.body none wins_nil none (fun _ hx ↦ nomatch hx) 0 0 0 w89a hpc rfl (body_ok hM) trivial
      ⟨⟨_, _, rfl, rfl, by rw [lit_nat (by decide)]; exact hr⟩, trivial⟩ [(0, 0, 8), (1, 0, 176), (2, 0, 8)] lim_ok
      (by decide +kernel) ⟨fun st' hh hB _ _ ↦ ?_, trivial⟩
    obtain ⟨hm, -, hpc'⟩ := hh
    dsimp only at hm hpc'
    exact ret_leaf hf hM hm hB hpc' rfl (by decide +kernel) (by decide +kernel)
      (.inr (.inl (out_lit hm (r := 1) (sz := 176) rfl (by decide) (by decide) (by decide +kernel))))
  · refine walkI h.1 hf hp hM.body none wins_nil none (fun _ hx ↦ nomatch hx) v 0 0 w89e hpc rfl (body_ok hM) trivial
      ⟨⟨_, _, rfl, rfl, by rw [lit_nat (by decide)]; exact hr⟩, ⟨_, v, rfl, rfl, hr8⟩, trivial⟩ [(1, 0, 176)]
      ⟨⟨_, rfl, rfl⟩, trivial⟩ (by decide +kernel) ⟨fun st' hh hB hs _ ↦ ?_, trivial⟩
    obtain ⟨hm, -, hpc'⟩ := hh
    dsimp only at hm hpc'
    have hos : WordAt st'.data.dmem osF 8 osT.toNat := by
      have h0 := word_kept hm (r := 2) (c := osF) (sz := 8) (o := 0) (n := 8) (v := osT.toNat) rfl (by decide)
        (by decide +kernel) (Spawn.at0 hv.2)
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
    exact ret_leaf hf hM hm hB hpc' rfl (by decide +kernel) (by decide +kernel) (.inr (.inr
      ⟨out_lit hm (r := 1) (sz := 176) rfl (by decide) (by decide) (by decide +kernel), v, .inl ⟨hv.1, hos⟩,
        out_word hm (r := 1) (sz := 176) (o := 8) rfl (by decide) (.var 1) (by decide +kernel)⟩))

/-- **The call of `try_statx`.** -/
theorem from84 (hp : NativeRustcX64.Placed code k) (herr : ErrnoLocationSpec rt S0 c) (hst : Stat64Spec rt S0)
    (hts : TryStatxOsSpec rt S0 tb) (h : AttrPre rt S σ0 tb m0) (hn : len m0 < 384) (hS : 608 + S0 ≤ S)
    (hpc : st.pc = Host.addrOf (k + 84)) (hM : M rt S σ0 m0 8 σ kr st.data) (hz : Zb m0 st.data) :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hf := fn_ok h (show 608 ≤ S by omega)
  refine walkI h.1 hf hp hM.body none wins_nil (Lb := Lb) (Rf := Rf) (tp := tp) none (fun _ hx ↦ nomatch hx) 0 0 89 w84 hpc rfl (body_ok hM) trivial
    trivial [(0, 0, 8)] ⟨⟨_, rfl, rfl⟩, trivial⟩ (by decide +kernel) ⟨fun st' hh hB hs _ ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc'⟩ := hh
  dsimp only at hm hpc'
  have hM1 := call_leaf hf hM hm hB hs ⟨⟨_, rfl, rfl⟩, trivial⟩ rfl rfl rfl rfl (by decide +kernel)
  have hrsp := hM1.rsp.trans (BitVec.add_zero _)
  have hz1 : Zb m0 st'.data := frm_above hf (by decide) hM.body wins_nil hs (by omega) (by omega) hz
  have hdi : reg st'.data .rdi = frm 608 m0 + BitVec.ofNat 64 392 :=
    (hm.regs .rdi (.ptr 0 392) rfl).trans (ptr_frm 392)
  have hdx : reg st'.data .rdx = frm 608 m0 + BitVec.ofNat 64 8 := (hm.regs .rdx (.ptr 0 8) rfl).trans (ptr_frm 8)
  refine Eventually.bind (TopoOrOut.call (hts σ) hpc'.1 ⟨hM1.io h.1 (fun _ hp ↦ wsF_named (outs h) hp) hf hS (by decide),
    by rw [hdi]; exact frm_outN h.1 hf hM1 hS (by decide) (by decide),
    by rw [hdx]; exact frm_cstr hf hM1 hS (by decide) (by omega) hz1⟩) fun st2 hc ↦ ?_
  rcases hc with ⟨h1, h2, σ1, ef, hr⟩ | hc
  rotate_left
  · exact .done _ (.inr hc)
  rw [hdi] at ef hr
  obtain ⟨g1, g2⟩ := frm_g (L := []) (b := 576) (o := 392) (n := 176) hf (by decide) (by decide)
  refine from89 hp herr hst h hn hS (h1.trans hpc'.2) (hM1.call hf ef h2 hS (L' := []) (.refl _) g1 g2 (b := 576) rfl
    rfl
    rfl) ?_ ?_
  · exact hf.call_frm hM1.body ef hrsp hS (L' := []) (.refl _) (by omega) (fun i hi hp ↦ by
      obtain rfl : i = 0 := by omega
      exact hp.elim (hf.frm_off (by decide) (by omega) (.inl (by omega))) (frm_iog hf (by omega))) hz1
  · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add] at hr
    exact hr

/-- **The zero byte after the copy.** -/
theorem from15 (hp : NativeRustcX64.Placed code k) (herr : ErrnoLocationSpec rt S0 c) (hst : Stat64Spec rt S0)
    (hts : TryStatxOsSpec rt S0 tb) (h : AttrPre rt S σ0 tb m0) (hn : len m0 < 384) (hS : 608 + S0 ≤ S)
    (hpc : st.pc = Host.addrOf (k + 15)) (hM : M rt S σ0 m0 8 σ (krc m0) st.data) :
    Eventually (step1 Host.exe) (Goal rt S σ0 m0) st := by
  have hS' : 608 ≤ S := by omega
  have hf := fn_ok h hS'
  obtain ⟨rbp, rbx, r14, r15, -⟩ := hM.kr
  have hl : (reg st.data .r14).toNat = len m0 := congrArg BitVec.toNat r14
  have hat : ∀ o < 616, (frm 608 m0 + BitVec.ofNat 64 o).toNat = (rspOf m0).toNat - 608 + o := fun o ho ↦ hf.frm_at ho
  have h1 := h.1.1.1.1.1.1
  have h2 := h.1.1.1.1.1.2.1
  generalize hx : frm 608 m0 + BitVec.ofNat 64 (8 + len m0) = x
  have hxn : x.toNat = (rspOf m0).toNat - 608 + (8 + len m0) := by rw [← hx]; exact hat _ (by omega)
  have hxm : Mapped st.data.dmem x 1 := fun i hi ↦ hM.body.stack hf.pre hf.take_off _ (by
    rw [← hx, addr_add]
    exact hf.frm_scr (by omega))
  have hadr : reg st.data .rbp + reg st.data .r14 + BitVec.ofNat 64 18446744073709551024 = x := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, rbp, hat 600 (by decide), hl, hxn]
    omega
  refine walk_run (env := { Env.ofMachine st.data [(x, 1)] (fun _ ↦ 0) 0 with roRegions := [] }) hp w15
    { noWrap := fun r b n hb ↦ ?_, mapped := fun r b n hb ↦ ?_, disjointOf := fun r r' b b' n n' _ hne hb hb' ↦ ?_ }
    (fun lf hlf ↦ ?_) hpc (match_ofMachine_ro ⟨rfl, trivial⟩ trivial trivial trivial ⟨?_, trivial⟩) [(0, 0, 1)]
    (fun lf hlf ↦ ?_) fun lf hlf st' hh hk hs ↦ ?_
  · cases List.mem_singleton.mp (List.mem_of_getElem? hb)
    show x.toNat + 1 ≤ 2 ^ 64
    omega
  · cases List.mem_singleton.mp (List.mem_of_getElem? hb)
    exact hxm
  · have k1 := (List.getElem?_eq_some_iff.mp hb).1
    have k2 := (List.getElem?_eq_some_iff.mp hb').1
    simp only [Env.ofMachine, List.length_singleton] at k1 k2
    omega
  · rw [List.mem_singleton] at hlf
    subst hlf
    exact trivial
  · refine PerfCores.alias0 ?_
    unfold atS
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    exact hadr
  · rw [List.mem_singleton] at hlf
    subst hlf
    decide +kernel
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm, -, hpc'⟩ := hh
  dsimp only at hm hpc'
  -- The walk writes the one byte.
  have hs1 : ∀ p, p.toNat ≠ x.toNat → st'.data.dmem.get? p = st.data.dmem.get? p := fun p hp ↦ hs p fun hq ↦ hp (by
    obtain ⟨q, hq, b, sz, hb, k1, k2⟩ := hq
    rw [List.mem_singleton] at hq
    subst hq
    cases hb
    simp only at k1 k2
    omega)
  have hB : Body rt σ0 [] (Wr S (wsF (ou m0)) m0) σ0.live m0 σ [] st'.data := hM.body.write hf.wrOk hk
    (V := fun p ↦ p.toNat = x.toNat) (fun p hp ↦ hs1 p hp) fun p hp ↦ .inl (.inl (by
      rw [scratch_iff h1]
      omega))
  have hzb : Zb m0 st'.data := by
    have := word_written hm (r := 0) (o := 0) (n := 1) (b := x) (sz := 1) rfl (by decide) (v := .lit 0)
      (by decide +kernel) (by rw [lit_nat (by decide)]; decide)
    rw [lit_nat (by decide), show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, ← hx] at this
    exact this
  have hreg : ∀ r, Metadata.w15.S0.reg r = some (.reg r) → reg st'.data r = reg st.data r := fun r hr ↦ hm.regs r _ hr
  have hM1 : M rt S σ0 m0 8 σ (krc m0) st'.data :=
    ⟨hB, (hreg .rsp rfl).trans hM.rsp, hm.df.trans hM.df, fun q hq ↦ by
      obtain ⟨k1, k2⟩ := sv_off (b := 576) (F := 608) (pu := pu) rfl hq
      exact (hM.saved q hq).of_agree fun i hi ↦ hs1 _ (by rw [addr_add, hat _ (by omega)]; omega), fun r hr ↦ by
      simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (hreg .r12 rfl).trans (hM.cs .r12 (by simp [cs]))
      · exact (hreg .r13 rfl).trans (hM.cs .r13 (by simp [cs])),
      ⟨(hreg .rbp rfl).trans rbp, (hreg .rbx rfl).trans rbx, (hreg .r14 rfl).trans r14, (hreg .r15 rfl).trans r15,
        trivial⟩⟩
  -- The search.
  obtain ⟨p1, p2⟩ := pool_ok h
  obtain ⟨rbp', -, r14', r15', -⟩ := hM1.kr
  refine Eventually.bind (scan hp (p := frm 608 m0 + BitVec.ofNat 64 8) (n := len m0)
    ⟨by rw [rbp', hat 600 (by decide), hat 8 (by decide)], r15', congrArg BitVec.toNat r14', hn,
      ⟨fun i hi ↦ hB.stack hf.pre hf.take_off _ (by
        rw [addr_add]
        exact hf.frm_scr (by omega)), by unfold NoWrap; rw [hat 8 (by decide)]; omega⟩,
      ⟨fun i hi ↦ hB.kept _ (not_zone p1 (fun _ _ ↦ not_inBlks_nil) i hi) (p1.1 i hi), p1.2.1⟩, p2⟩ hpc') fun st2 ⟨hkp, hd⟩ ↦ ?_
  have hM2 : M rt S σ0 m0 8 σ [] st2.data := hM1.kp hkp rfl rfl ⟨(hkp.regs .rbp rfl).trans rbp',
    (hkp.regs .rbx rfl).trans hM1.kr.2.1, trivial⟩
  rcases hd with hd | hd
  · refine from84 hp herr hst hts h hn hS hd hM2 ?_
    unfold Zb
    rw [hkp.mem]
    exact hzb
  · exact from104 hp h hS' hd hM2

/-- **`metadata` meets its contract**, with 608 bytes of stack besides its calls' `S0`. -/
theorem metadata_spec (hp : NativeRustcX64.Placed code k) (hcpy : MemcpySpec rt S0) (herr : ErrnoLocationSpec rt S0 c)
    (hst : Stat64Spec rt S0) (hts : TryStatxOsSpec rt S0 tb) (hcs : CStrStatSpec rt S0 tb) (hS : 608 + S0 ≤ S) :
    MetadataSpec rt S tb := by
  rintro σ0 m0 h
  rw [show Kraken.label! metadataLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  have hS' : 608 ≤ S := by omega
  have hf := fn_ok h hS'
  have hB0 : Body rt σ0 [] (Wr S (wsF (ou m0)) m0) σ0.live m0 σ0 [] m0 := Body.start hf.pre (.refl _)
  refine walkI (st := ⟨m0, Host.addrOf (k + 0)⟩) h.1 hf hp hB0 none wins_nil none (fun _ hx ↦ nomatch hx) 0 0 15 wEntry
    rfl rfl ⟨((ptr_frm 608).trans (frm_top 608 m0)).symm, (BitVec.add_zero _).symm, trivial⟩ trivial trivial
    [(0, 0, 608)] ⟨⟨_, rfl, rfl⟩, trivial⟩ (by decide +kernel)
    ⟨fun st' hh hB hs _ ↦ ?_, fun st' hh hB hs _ ↦ ?_, trivial⟩ <;> obtain ⟨hm, hcd, hpc'⟩ := hh <;>
    dsimp only at hm hcd hpc'
  · -- A long path: the tail call.
    have hM0 : Md rt S 608 σ0 [] (wsF (ou m0)) σ0.live m0 [] [.rbx, .rbp, .r12, .r13, .r14, .r15] 608 σ0 [] [] m0 :=
      Md.at_entry hf hB0 h.1.1.1.2.1
    obtain ⟨g1, g2, g3, g4⟩ := hM0.tail hf wins_nil hm hs ⟨⟨_, rfl, rfl⟩, trivial⟩ rfl rfl rfl (by decide +kernel)
      (by decide +kernel)
    have hr' : rspOf st'.data = rspOf m0 - BitVec.ofNat 64 0 := g1.trans (BitVec.sub_zero _).symm
    have hdi : reg st'.data .rdi = reg m0 .rdi := (hm.regs .rdi (.ptr 1 0) rfl).trans (BitVec.add_zero _)
    have hsi : reg st'.data .rsi = reg m0 .rsi := hm.regs .rsi (.reg .rsi) rfl
    have hdx : reg st'.data .rdx = reg m0 .rdx := hm.regs .rdx (.reg .rdx) rfl
    have hbig : 384 ≤ len m0 := by
      have := of_decide_eq_true (above64.symm.trans hcd.1)
      rw [lit_nat (by decide)] at this
      exact this
    refine (TopoOrOut.call (hcs σ0) hpc' ⟨⟨ioTail h.1 (fun _ hp ↦ wsF_named (outs h) hp) hf hB g1 g3
      (by omega), ?_, ?_⟩, by rw [hdx]; exact hbig⟩).mono fun st2 hc ↦ hc.imp (fun ⟨k1, k2, σ1, ef, hr⟩ ↦
        ⟨k1.trans g2, k2.trans (by rw [g1]), σ1, ?_, by rwa [hdi] at hr⟩) id
    · rw [hdi]
      exact ⟨⟨hB.callerBytes hf.pre hr' (by omega) h.2.1.1.1 fun _ _ ↦ not_inBlks_nil, h.2.1.1.2⟩, h.2.1.2⟩
    · rw [hsi, hdx]
      exact hB.callerBytes hf.pre hr' (by omega) h.2.2 fun _ _ ↦ not_inBlks_nil
    · rw [hdi] at ef
      exact Md.tail_eff hf hB g1 g4 (.refl _) (by omega) ef (L' := []) (.refl _)
        (fun p hp ↦ .inl (.inr (hp.elim (fun h ↦ ⟨_, List.mem_cons_self, h⟩) io_ws_in))) (fun p hp ↦ ws_out hp)
        (.refl _)
  · -- A short one: `memcpy`.
    have hn : len m0 < 384 := by
      have := of_decide_eq_false (above64.symm.trans hcd.1)
      rw [lit_nat (by decide)] at this
      exact Nat.lt_succ_of_le (Nat.not_lt.mp this)
    have hM1 : M rt S σ0 m0 0 σ0 (krc m0) st'.data := Md.start hf hB0 wins_nil h.1.1.1.2.1 hm hB hs
      ⟨⟨_, rfl, rfl⟩, trivial⟩ rfl rfl (by decide +kernel) (by decide +kernel)
      ⟨(hm.regs .rbp (.ptr 0 600) rfl).trans (ptr_frm 600), (hm.regs .rbx (.ptr 1 0) rfl).trans (BitVec.add_zero _),
        hm.regs .r14 (.reg .rdx) rfl, (hm.regs .r15 (.ptr 0 8) rfl).trans (ptr_frm 8), trivial⟩
    have hrsp := hM1.rsp.trans (BitVec.add_zero _)
    have hdi : reg st'.data .rdi = frm 608 m0 + BitVec.ofNat 64 8 := (hm.regs .rdi (.ptr 0 8) rfl).trans (ptr_frm 8)
    have hsi : reg st'.data .rsi = reg m0 .rsi := hm.regs .rsi (.reg .rsi) rfl
    have hdx : (reg st'.data .rdx).toNat = len m0 := congrArg BitVec.toNat (hm.regs .rdx (.reg .rdx) rfl)
    have hbuf := (hf.frm_out hM1.body hrsp hS (o := 8) (n := len m0) (by decide) (by omega)).1
    refine Eventually.bind (memcpy_call (rt := rt) (σ := σ0) (n := len m0) hcpy hpc'.1
      (hM1.callOk hf hS (by decide) (tk := []) (L' := []) (.refl _)) hdx (by rw [hdi]; exact hbuf.1)
      (by rw [hsi]; exact hB.callerBytes hf.pre hrsp hS h.2.2 fun _ _ ↦ not_inBlks_nil) (fun i hi hp ↦ ?_) (.inr ?_)
      (by rw [hdi]; exact hbuf.2)) fun st2 ⟨h1, h2, ef⟩ ↦ ?_
    · rw [hdi, hsi] at hp
      obtain ⟨j, hj, he⟩ := inRange_off hp
      refine (h.2.2.2.2 i hi).2 (he ▸ ?_)
      rw [addr_add]
      exact hf.frm_scr (by omega)
    · exact Nat.le_of_eq (by rw [hdi, show rspOf st'.data = _ from hrsp, hf.frm_at (by decide), hf.frm_toNat])
    · rw [hdi] at ef
      obtain ⟨g1, g2⟩ := frm_g0 (L := []) (b := 576) (o := 8) (n := len m0) hf (by omega) (by omega)
      exact from15 hp herr hst hts h hn hS (h1.trans hpc'.2) (hM1.call hf ef h2 hS (L' := []) (.refl _) g1 g2 (b := 576)
        rfl rfl rfl)

#guard_axioms metadata_spec

end

end

end ProverAsm.Runtime.Topo.Stat.Metadata
