module

public import ProverX64V3Clmul.Whir.LigeroOpen.Rows
public import ProverX64V3Clmul.Whir.LigeroOpen.Seams
public import ProverX64V3Clmul.Whir.Open.HeapWalk.Grow
public meta import ProverX64V3Clmul.Whir.LigeroOpen.Seams
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.WalkCmd
import ProverAsm.Heavy

/-!
# `LigeroWitness::open`: the call of `CutTree::groups`

`t184`: from the opened rows to `c193`, where the groups of the queries are in a new list.
-/

namespace ProverX64V3Clmul.Whir.LigeroOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverAsm.Runtime hiding setAt byteOf
open ProverX64V3Clmul.Whir.LigeroWitnessOpen (code)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverX64V3Clmul.Whir.Open (Has GroupsSpec PositionsPre ListPost)
open ProverAsm.Statement.Commit (cutOf UsizeAt)
open ProverAsm.Statement.Commit.X64 (Regions)

set_option Elab.async false

@[expose] public section

sym_walk w184 := run code (jumpTable code) [193] c184.i c184.S

def s184 : List (Nat × Sym) := [(45, .var 51)]
def m184 : List (Nat × Nat × Nat) := [(0, 336, 33), (0, 344, 34), (0, 352, 35)]

theorem e184 : callC 656 s184 [] c184 c193 w184.S0 [] [(0, 336, 360)] m184 = true := by decide +kernel
theorem r184 : w184.S0.reg .rsp = some (.ptr 0 0) ∧ w184.S0.reg .rdi = some (.ptr 0 336) ∧ w184.S0.reg .rsi = some (.var 28) ∧ w184.S0.reg .rdx = some (.var 3) ∧ w184.S0.reg .rcx = some (.var 2) := by decide +kernel

end

public section

local notation "Ev" => Eventually (step1 Host.exe)

theorem sym184 : (Commit.CutTreeGroups.entryLabel : Label) = "_RNvMs1_NtCs1Q7I9Pn6ABD_14pcs_x86v3clmul6merkleNtB5_7CutTree6groups" := by decide +kernel

section
variable [Host] {x : Fx} {v : Vw} {ob : BitVec 64} {k : Nat} {g : Nat → BitVec 64} {st : MachineState} (hv : Ok' x v)
include hv

theorem F193.good {gp : BitVec 64} {gc : Nat} : Good x k c193 (blks (osG v ob gp gc)) (F193 v ob gp gc) := fun _ _ h hp ↦ ⟨h.toGh.regs hv hp trivial trivial trivial .nil trivial, fun _ h ↦ absurd h List.not_mem_nil⟩

/-- A byte of the queries is read only. -/
theorem q_byte {q : BitVec 64} (hq : InRange v.a.q (8 * v.nq) q) : x.Rd q := by
  obtain ⟨i, hi, rfl⟩ := exists_off (b := (v.a.q, 8 * v.nq)) hq
  have hi : i < 8 * v.nq := hi
  have := (hv.q (i / 8) (by omega)).2.2 (i % 8) (by omega)
  rwa [shift_add, show 8 * (i / 8) + i % 8 = i by omega] at this

/-- The queries, as a callee reads them. -/
theorem q_at {new : List (BitVec 64 × Nat)} {d : MachineData} (hp : Hp x new d) : ProverAsm.Statement.Whir.UsizesAt d.dmem v.a.q v.a.qs := by
  have hw : NoWrap v.a.q (8 * v.nq) := by have := hv.qw; unfold NoWrap; omega
  have h1 : Has v.nq v.q v.a.q d := fun t ht ↦ by
    rw [← hv.qs t ht]
    exact Open.wordOf_congr fun i hi ↦ hp.read hv.ok ((hv.q t ht).2.2 i hi)
  have := h1.usizes (fun i hi ↦ hp.live hv.ok (.inl (q_byte hv (inRange_lt (a := v.a.q) hi)))) hw
  rwa [show (List.range v.nq).map v.q = v.a.qs from List.ext_getElem (by simp [Vw.nq]) fun i h1 h2 ↦ by rw [List.getElem_map, List.getElem_range]; exact List.getD_eq_getElem _ _ h2] at this

/-- **The groups of the queries.** -/
theorem t184 (hp : Placed code k) {Sr : Nat} (hgs : GroupsSpec x.rt Sr) (hSr : Sr + 656 ≤ x.S) (h : HAt x k c184 (blks (osL v ob (16 * v.nq))) (F184 v ob) g st) :
    Ev (fun st' ↦ (∃ gp gc g', HAt x k c193 (blks (osG v ob gp gc)) (F193 v ob gp gc) g' st') ∨ Runtime.AllocAbort st') st := by
  have f := h.p
  have hxo := hv.ok
  have hnq := hv.sizes
  have hc6 : cutOf v.a.N < 64 := by unfold cutOf; split <;> decide
  refine h.at2.walk hp w184 (by exact ⟨rfl, trivial⟩) ⟨fun st1 hl ↦ ?_, trivial⟩
  have hS : Sr + x.F ≤ x.S := by rw [hv.F]; exact hSr
  have hb0 : (c184.regions g)[0]? = some (g 17, 664) := rfl
  have hbE : (c184.envAt k g st.data).base 0 = g 17 := Env.base_eq hb0
  have hrdi : reg st1.data .rdi = g 17 + BitVec.ofNat 64 336 := (hl.1.regs .rdi _ r184.2.1).trans (eval_ptr (env := c184.envAt k g st.data) hb0 336)
  have hrsi : (reg st1.data .rsi).toNat = cutOf v.a.N := by
    rw [show reg st1.data .rsi = _ from hl.1.regs .rsi _ r184.2.2.1, gv (E := c184.envAt k g st.data) f.g28, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hrdx : reg st1.data .rdx = v.a.q := (hl.1.regs .rdx _ r184.2.2.2.1).trans f.g3
  have hrcx : (reg st1.data .rcx).toNat = v.nq := by
    rw [show reg st1.data .rcx = _ from hl.1.regs .rcx _ r184.2.2.2.2, gv (E := c184.envAt k g st.data) f.g2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsp := h.rsp hl.1 r184.1
  obtain ⟨hp1, hs1⟩ := h.leaf hxo hl.1 (lim := []) (by rw [hv.F]; decide +kernel) fun _ h ↦ absurd h List.not_mem_nil
  obtain ⟨⟨σr, hh⟩, hdf⟩ := id hp1
  obtain ⟨c1, c2⟩ := hxo.callee hsp hS hh hdf
  have hfr := fun q hq ↦ h.frame_rng hxo hsp hS (o := 336) (n := 24) (by decide) (by rw [hv.F]; decide) (q := q) hq
  obtain ⟨rm, rR⟩ := h.frame_reg hxo hh hdf hsp hS (o := 336) (n := 24) (by decide) (by rw [hv.F]; decide) (by decide)
  have hqb := fun q hq ↦ q_byte hv (q := q) hq
  have hqw : NoWrap v.a.q (8 * v.nq) := by have := hv.qw; unfold NoWrap; omega
  have hq0 := hv.nq0
  have hpre : PositionsPre x.rt Sr σr v.tree.cut v.a.qs st1.data := by
    refine ⟨c1, c2, hc6, hrsi, hrcx, List.length_pos_iff.mp hq0, by rw [hrdx]; exact q_at hv hp1, by rw [hrdi]; exact rm, ?_⟩
    rw [hrdi, hrdx]
    refine ⟨fun r hr ↦ ?_, List.pairwise_pair.mpr (ChunkWalk.apart_of (by show 0 < 24; decide) (by show 0 < 8 * v.nq; omega) fun i hi j hj e ↦ ?_)⟩
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact rR.1 _ (List.mem_singleton_self _)
      · obtain rfl := List.mem_singleton.mp hr
        refine ⟨⟨hqw, ChunkWalk.apart_of (by show 0 < 8 * v.nq; omega) (by omega) fun i hi j hj e ↦ (hxo.rd _ (hqb _ (inRange_lt hi))).2 (.inl ?_)⟩, fun i hi ho ↦ (hxo.rd _ (hqb _ (inRange_lt hi))).1 (hh.own _ ho), fun l hl i hi hq ↦ ?_⟩
        · rw [e]; exact (hxo.low hsp hS).2 (inRange_lt hj)
        · exact hv.qgot l hl i hi hq
    · exact (hxo.rd _ (hqb _ (inRange_lt hj))).2 (e ▸ (hfr _ (inRange_lt hi)).1)
  have hkk : Regs x c184 (blks (osL v ob (16 * v.nq))) g := h.regs
  refine (h.call hxo hl.1 (l := Commit.CutTreeGroups.entryLabel) (by rw [sym184]; exact hl.2.2) (B := c193) (Stp := Runtime.AllocAbort) (Pc := fun m ↦ m = st1.data) (Qc := fun m m' ↦ m = st1.data ∧ ListPost x.rt Sr σr (v.tree.groups v.a.qs) m m')
    (fun m hm ↦ by subst hm; exact (hgs σr v.tree v.a.qs _ hpre).mono fun _ h ↦ h.imp_left fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, rfl, h3⟩) rfl rfl (σ := s184) (res := []) (resM := m184) (lim := []) (clim := [(0, 336, 360)]) (hv.F.symm ▸ e184)
    (fun _ h ↦ h) hkk (W := InRange (g 17 + BitVec.ofNat 64 336) 24) (fun q hq ↦ .inl (hfr q hq).2.2) (P' := fun new g' d ↦ ∃ gp gc, new = blks (osG v ob gp gc) ∧ F193 v ob gp gc g' d) fun d2 hq ↦ ?_).mono
    fun st2 h2 ↦ h2.imp_left fun ⟨_, h2⟩ ↦ by
      obtain ⟨gp, gc, rfl, f2⟩ := h2.p
      exact ⟨gp, gc, _, h2.imp fun _ ↦ f2⟩
  obtain ⟨σ', gp, gc, hpost, hng, hsw, hfresh, ⟨⟨cap, hc0, hc8, hc16, hle, -⟩, hus⟩, hcap, hdf'⟩ := hq.2
  rw [hrdi] at hpost hc0 hc8 hc16 hcap
  have hcc : cap = gc := by exact (ProverAsm.Bus.X64.wordAt_of_usizeAt hc0).2.symm.trans (ProverAsm.Bus.X64.wordAt_of_usizeAt hcap).2
  subst hcc
  have hE := Eff.gain hxo hsp hS hh hdf hpost hng hsw (fun c hc ↦ by obtain rfl := List.mem_singleton.mp hc; exact hfresh) (fun q hq ↦ .inl (hfr q hq).1) hdf'
  have hnd : ∀ y ∈ blks (osL v ob (16 * v.nq)), y ≠ (gp, 8 * cap) := fun y hy e ↦ hfresh.2.2 (e ▸ hh.mem_live hy)
  refine ⟨_, hE, ?_⟩
  have w : ∀ {o n : Nat}, UsizeAt d2.dmem (g 17 + BitVec.ofNat 64 o) n → word d2.dmem ((c184.envAt k g st.data).base 0 + BitVec.ofNat 64 o) = BitVec.ofNat 64 n := fun {o n} h ↦ by
    rw [hbE]; exact word_at (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h.1]; exact ProverAsm.Bus.X64.wordAt_of_usizeAt h)
  have e33 : gC s184 [] m184 (c184.envAt k g st.data) d2 33 = BitVec.ofNat 64 cap := w hc0
  have e34 : gC s184 [] m184 (c184.envAt k g st.data) d2 34 = gp := (w (o := 344) (by have := hc8; unfold ProverAsm.Statement.Commit.off at this; rwa [shift_add] at this)).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  have e35 : gC s184 [] m184 (c184.envAt k g st.data) d2 35 = BitVec.ofNat 64 v.gs.length := w (o := 352) (by have := hc16; unfold ProverAsm.Statement.Commit.off at this; rwa [shift_add] at this)
  have hF : Same x (blks (osL v ob (16 * v.nq))) st.data.dmem d2.dmem (fun q ↦ InLim (c184.envAt k g st.data) [] q ∨ InRange (g 17 + BitVec.ofNat 64 336) 24 q) →
      F193 v ob gp cap (gC s184 [] m184 (c184.envAt k g st.data) d2) d2 := fun hs ↦
    { toGh := f.toGh.keep fun j hj ↦ by
        rw [gC_gok s184 [] m184 _ d2 j ((by decide : ∀ j < 30, (exOf [] m184).contains j = false) j hj)]
        exact ChunkWalk.gOf_low (N := 30) (by decide) _ hj
      g30 := f.g30, g32 := f.g32, g33 := e33, g34 := e34, g35 := e35, g45 := f.g51
      blk := by
        have hb := f.blk.keep hs (fun _ ho ↦ mem_blks ho) fun o ho q hq hW ↦ hW.elim noW fun hW ↦
          (hxo.base_off (h.hp.byte (mem_blks ho) hq).2).1 (hfr q hW).1
        refine ⟨List.nodup_cons.mpr ⟨fun hm ↦ hnd _ hm rfl, hb.nd⟩, fun o ho ↦ ?_⟩
        rcases List.mem_cons.mp ho with rfl | ho
        · exact ⟨Nat.mul_le_mul_left 8 hle, Open.usizesAt_has hus⟩
        · exact hb.all o ho }
  have hp2 : Hp x (blks (osG v ob gp cap)) d2 := hE.hp
  have hs2 : Same x (blks (osL v ob (16 * v.nq))) st.data.dmem d2.dmem (fun q ↦ InLim (c184.envAt k g st.data) [] q ∨ InRange (g 17 + BitVec.ofNat 64 336) 24 q) := fun q hq hn ↦
    (hE.same q (.inr hq) fun h ↦ hn (.inr h)).trans (hs1 q hq fun h ↦ hn (.inl h))
  obtain ⟨r1, r2⟩ := F193.good (k := k) hv _ _ (hF hs2) hp2
  exact ⟨r1, r2, fun _ ↦ ⟨gp, cap, rfl, hF hs2⟩⟩

end

end

#guard_axioms t184

end ProverX64V3Clmul.Whir.LigeroOpen
