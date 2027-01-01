module

public import ProverX64V3Clmul.Execute.ExecOnce.Steps4
public import ProverX64V3Clmul.Execute.ExecOnce.Walks3
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `execute_once` (x86-64): from `p231` to `Plan::new`'s dispatch's head (231 to 244)

From `p231` the walk `wP231` stores the job's captures in the frame and calls `__tls_get_addr@PLT`
(243) on `IN_TASK`'s `tls_index` (`inTaskTlsldLabel`, the GOT's module and offset pair), which
returns to the dispatch kit's head (244, `tlsC`).

`TlsIdx c`: `IN_TASK`'s `tls_index`, 16 bytes, an area of the entry (`Fr.Area`: data memory, not
wrapping, off the stack, none of it the runtime's), its offset word `0` (a local-dynamic access: the
module's block, `IN_TASK@DTPOFF` added after the call). Producer: the image (the GOT's pair, as
`Contract.AppendRoAt` states it for `RowSet::append`'s publication) with `Entry`'s areas; open.

`PTls c nc hs ctrl N tb` at `tlsC`: `P231`'s facts (the leaf writes only the frame and the call
gives the runtime nothing, so the function's blocks and the runtime's live blocks are kept), and
ghost 51 (RAX) `tb`, the thread's block of `IN_TASK`'s module (`TlsGetAddrSpec`'s `tb`).

- `p231_mem`: the events and the index table under memory that agrees on the function's blocks;
- `tls_step`: `p231` to `tlsC`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverX64V3Clmul.Execute.SegRun (Fr)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverAsm.Model.Execute (RHint)

@[expose] public section

/-- **`IN_TASK`'s `tls_index`**: an area of the entry, its offset word `0`. -/
structure TlsIdx [Kraken.Labels] (c : Call) : Prop where
  area : c.fr.Area (addrOf inTaskTlsldLabel) 16
  off : WordAt c.m0.dmem (addrOf inTaskTlsldLabel + 8#64) 8 0

/-- **At `tlsC`** (244, the dispatch's head): `P231`'s facts, ghost 51 (RAX) the thread's block
`tb` of `IN_TASK`'s module. -/
structure PTls [Kraken.Labels] (c : Call) (nc : Nat) (hs : List (Nat × List RHint)) (ctrl : BitVec 64)
    (N : Nat) (tb : BitVec 64) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends P231 c nc hs ctrl N g d where
  g51 : g 51 = tb

end

public section

variable [Host] {k : Nat} {c : Call} {nc : Nat} {hs : List (Nat × List RHint)} {ctrl : BitVec 64}
  {N : Nat}

omit [Host] in
/-- **`P231`'s memory facts under memory that agrees on the function's blocks**: the events' first
`h` slots and the index table. -/
theorem p231_mem {g : Nat → BitVec 64} {d d' : DataMem} {bl : List Region} (hT : TabBlk nc g bl)
    (hag : ∀ X ∈ chBlk ((hs.length + 1023) / 1024) g ++ evBlk hs.length g ++ bl, ∀ j < X.2,
      d'.get? (X.1 + BitVec.ofNat 64 j) = d.get? (X.1 + BitVec.ofNat 64 j))
    (hev : EventsOk c nc hs ctrl N d (g 34) hs.length)
    (hat : AtOk d (g 32) nc (hmFold nc hs hs.length).1) :
    EventsOk c nc hs ctrl N d' (g 34) hs.length ∧ AtOk d' (g 32) nc (hmFold nc hs hs.length).1 := by
  refine ⟨?_, ?_⟩
  · by_cases h0 : hs.length = 0
    · exact fun i hi => absurd hi (by omega)
    · refine hev.of_agree fun j hj =>
        hag (g 34, 32 * hs.length) (List.mem_append_left _ (List.mem_append_right _ ?_)) j hj
      simp [evBlk, h0]
  · rcases hT with ⟨rfl, -⟩ | ⟨-, rfl⟩
    · exact fun pc hpc => absurd hpc (Nat.not_lt_zero _)
    · exact hat.of_agree fun j hj =>
        hag (g 32, 4 * nc) (List.mem_append_right _ (List.mem_singleton_self _)) j hj

/-- **`p231`'s step**: the job's captures stored, `__tls_get_addr` on `IN_TASK`'s `tls_index`, to
the dispatch's head (`tlsC`) with its result `tb` in RAX. -/
theorem tls_step (hp : Placed code k) (he : Entry c) {tb : BitVec 64}
    (htls : TlsGetAddrSpec c.rt c.S tb) (hplt : PltJmp "__tls_get_addr") (hidx : TlsIdx c)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtC k c p231 (P231 c nc hs ctrl N) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtC k c tlsC (PTls c nc hs ctrl N tb) g' st') st := by
  have hP : P231 c nc hs ctrl N g st.data := hA.p
  obtain ⟨hrsp, hrdi⟩ := tls_call
  set E := p231.envAt k g st.data with hE
  obtain ⟨σ', bl, hrt, hT⟩ := hP.rt
  have hcl := he.ok.clean_of_area hidx.area
  refine At2.walk hp hA wP231 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hW := callOk2_within ok_p231
  have hkm : c.fr.Keeps st1.data := hA.kept.trans (hm.kept_ro hA.wf)
  have hreg0 := region0 (B := p231) (more := []) rfl hA
  have hb0 : E.base 0 = c.fr.base := Env.base_eq hreg0
  have hrsp1 : rspOf st1.data = c.fr.base := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
    show E.base 0 + BitVec.ofInt 64 0 = _
    rw [hb0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hrt1 := rtNow_leaf hA hrt hm hW (frame_writes he (more := []) rfl hA hrt)
  -- the leaf writes only the frame: the function's blocks kept
  have hsame : ∀ X ∈ chBlk ((hs.length + 1023) / 1024) g ++ evBlk hs.length g ++ bl, ∀ j < X.2,
      st1.data.dmem.get? (X.1 + BitVec.ofNat 64 j) = st.data.dmem.get? (X.1 + BitVec.ofNat 64 j) :=
    fun X hX j hj => leaf_same he (more := []) rfl hA hm hW (hrt.heapish hX j hj)
      fun q hq hq0 => absurd (List.mem_singleton.mp hq) hq0
  -- `IN_TASK`'s `tls_index` at the call
  have hrdi1 : reg st1.data .rdi = addrOf inTaskTlsldLabel := hm.regs .rdi _ hrdi
  have hw1 : wordOf st1.data.dmem (addrOf inTaskTlsldLabel + 8#64) 8 = 0 := by
    refine Eq.trans ?_ hidx.off.2
    apply wordOf_congr
    intro i hi
    rw [addr_add]
    exact area_leaf he (more := []) rfl rfl hA hm hW hidx.area (by omega)
  have hpre := he.ok.rtPre_call hrt1 hrsp1 hkm
  have hdf1 : st1.data.df = false := hm.df.trans hP.df
  refine (At2.call (B := tlsC) (P' := PTls c nc hs ctrl N tb) (H' := heap c) hA hm hpc
    (ProverX64V3Clmul.Runtime.TlsGetAddrSpec.plt htls hplt σ')
    ⟨hpre, by rw [hrdi1]; exact (hcl.mapped hkm), by rw [hrdi1]; exact hcl.1, (by call_rule hdf1)⟩ rfl
    (σ := []) (res := [(.rax, 51)]) (resM := []) (p := 10) (lim := lim0) (clim := []) (cp := [])
    (Rc := c.fr.rtFoot σ' st1.data fun _ ↦ False) ok_p231 fun st2 hq => ?_).mono
    fun _ h => ⟨_, h⟩
  obtain ⟨⟨σ'', hpost, hlive, hrax, hh⟩, hdf2⟩ := hq
  -- the call keeps the function's blocks
  have hkeepB : ∀ X ∈ chBlk ((hs.length + 1023) / 1024) g ++ evBlk hs.length g ++ bl, ∀ i < X.2,
      st2.data.dmem.get? (X.1 + BitVec.ofNat 64 i) = st1.data.dmem.get? (X.1 + BitVec.ofNat 64 i) :=
    fun X hX i hi => by
      refine hpost.2.2.2.1 _ ?_
      obtain ⟨hmap, -, hH⟩ := hrt1.handed X hX
      rintro (h | h | h | h)
      · exact (hH i hi).2.1 h
      · exact he.ok.not_scratchRet_of_heapish (hrt1.heapish hX i hi)
          (he.ok.scratch_sub hrsp1 (scratchRet_of_scratch' h))
      · exact h
      · have := hmap i hi
        rw [Option.isNone_iff_eq_none.mp h] at this
        exact absurd this (by decide)
  have hce := Fr.callEff_rt he.ok hrt1 hrsp1 hkm (G := fun _ ↦ False) (fun _ h => h.elim) hpost
    (E := E) (B := tlsC) (g' := gC [] [(.rax, 51)] [] E st2.data) (p := 10) (clim := [])
    (fun r b n hr i hi => (hm.kept_ro hA.wf) _ (hA.wf.mapped r b n hr i hi))
    (fun r b n hr i hi => ⟨Fr.not_own_clean hrt1.own (p1_clean he rfl rfl hA hr) hi,
      fun h => hA.outer r b n hr (by simp [p231]) i hi (he.ok.scratch_out hrsp1 h), id⟩)
  refine ⟨hce, (fun x hx => by cases hx), fresh2_none (B := tlsC) (p := 10) (by decide),
    (fun q hq => by cases hq), (fun q hq => by cases hq), fun a ha => ?_, ?_⟩
  · rw [List.append_nil] at ha
    exact (frame_cov (A := p231) (B := tlsC) (mA := []) (mB := []) rfl rfl rfl rfl (by rfl) a
      ha).elim .inl fun h => .inr (.inl h)
  · have h51 : gC [] [(.rax, 51)] [] E st2.data 51 = reg st2.data .rax := rfl
    obtain ⟨hev2, hat2⟩ := p231_mem hT (fun X hX j hj => (hkeepB X hX j hj).trans (hsame X hX j hj))
      hP.ev hP.at'
    exact
      { toP1Base := ⟨hdf2, hP.mf, hP.none, hP.g31, hP.g30, hP.g36⟩
        g33 := hP.g33
        g43 := hP.g43
        g45 := hP.g45
        ev := hev2
        at' := hat2
        cap := hP.cap
        evTab := hP.evTab
        g49 := hP.g49
        chunks := hP.chunks
        chTab := hP.chTab
        rt := ⟨σ'', bl, Fr.RtNow.same hrt1 hkm hpost hlive hh, hT⟩
        g51 := by rw [h51, hrax, hrdi1, hw1]; exact BitVec.add_zero _ }

end

end ProverX64V3Clmul.Execute.ExecOnce
