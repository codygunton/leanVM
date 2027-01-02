module

import ProverX64V3Clmul.Runtime.AllocAbortOf
public import ProverAsm.Commit.X64.Rows.RbDeep
public import ProverAsm.Commit.X64.Rows.RebAfter
public import ProverAsm.Commit.X64.Rows.BrLink
public import ProverX64V3Clmul.Ntt.RowsDisp.Br2
import ProverAsm.Heavy

/-!
# `additive_ntt_f64::rows`, tag 2: the link to the last dispatch (2024 to 2161)

`BtSite` has the facts at 2024: the cut of the walk that started at 756, the record since the entry, and the rows built.
`BtSite.run` is the dispatch, by `br2_dispatch`.
-/

namespace ProverAsm.Commit.X64.Rows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Term
open ProverAsm.Model.Ntt (rebuildT)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Ntt.AdditiveNttF64Rows (code)
open ProverX64V3Clmul.Ntt.BuiltRows (BrArgs)
open ProverX64V3Clmul.Ntt.RowsDisp (br2Site BrJob Br2Pre Br2At)

set_option Elab.async false

@[expose] public section

/-- The blocks at 2024: the parts, the output, the places, the rows built, and the sub-blocks. -/
abbrev btL (cap n : Nat) (ps : List Nat) (X : Tag2.Old) (g : Nat → BitVec 64) : List (BitVec 64 × Nat) :=
  [partB cap g, outB n ps.length g, (g 24, 8 * ps.length), (X.built, 8 * X.tot), (X.sub, 8 * ps.length)]

section
variable [Host]

/-- **The facts at 2024.** -/
structure BtSite (k : Nat) (rt : Runtime) (S : Nat) (σ0 σf : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (N start deep maxG nl n : Nat) (lane : Nat → Array K) (msg : List K) (ps : List Nat) (m0 : MachineData) (d1 : DataMem)
    (X : Tag2.Old) (val : Nat → Nat → K) (cap : Nat) (parts : List (Nat × Nat)) (ls : Nat → BitVec 64 × Nat)
    (bs : List (BitVec 64 × Nat)) (W : BitVec 64 → Prop) (g : Nat → BitVec 64) (st1 : MachineState) (σ : RtState) :
    Prop where
  arm0 : ArmPre rt S σ0 N n ps msg (reg m0 .rcx) m0
  arm : ArmPre rt S σf N n ps msg (reg m0 .rcx) { m0 with dmem := d1 }
  start_le : start ≤ deep
  deep_le : deep ≤ N
  N_le : N ≤ 63
  dim0 : 0 < N
  fits : n * 2 ^ N < 2 ^ 60
  small : n * 2 ^ (N - deep) ≤ 2 ^ 55
  lanes : ∀ t, lane t = laneMsg msg nl n (2 ^ (N - start)) t
  cut : At2 k { m0 with dmem := d1 } 608 (Out 608 [] σf S { m0 with dmem := d1 }) (Hp σf { m0 with dmem := d1 }) Tag2.dq
    (Tag2.AtDn rt σf { m0 with dmem := d1 } N deep n X ps cap parts) g st1 (rtRel σf.own)
  site : AtSite rt S σ0 T pool wp cell sc N start n lane msg ps m0 (btL cap n ps X g) σ ls bs W st1.data.dmem
  nodup : (btL cap n ps X g).Nodup
  ptr8 : X.built ≠ 0
  rows : ∀ r < parts.length * 2 ^ (N - deep), ∀ l < n,
    BytesAt st1.data.dmem (off X.built (8 * (r * n + l))) (val r l).toBytes
  val_eq : ∀ r l, val r l = rebuildT (planOf N start deep maxG n) msg.toArray nl (subsOf ps (N - deep)) r l
  tot : X.tot = parts.length * (n * 2 ^ (N - deep))
  tot_lt : X.tot < 2 ^ 60
  it : X.it = sc.tbs 0 + addrOf inTaskDtpoffLabel

end

end

public section

/-- A list of field elements is in memory, if each of them is. -/
theorem ksAt_of_words {d : DataMem} {a : BitVec 64} {ys : List K} (hnw : NoWrap a (8 * ys.length))
    (h : ∀ j < ys.length, BytesAt d (off a (8 * j)) (ys.getD j 0).toBytes) : KsAt d a ys := by
  refine ⟨hnw, fun i hi => ?_⟩
  have hi' : i < 8 * ys.length := by rwa [Twiddle.length_flatMap_toBytes] at hi
  have hj : i / 8 < ys.length := Nat.div_lt_of_lt_mul hi'
  have hb := h _ hj (i % 8) (by rw [K.toBytes, RunLayers.length_wordBytes]; omega)
  have e2 := Twiddle.getElem?_flatMap_toBytes ys (i / 8) (i % 8) hj (Nat.mod_lt _ (by decide))
  rw [show 8 * (i / 8) + i % 8 = i by omega, List.getElem?_eq_getElem hi] at e2
  rw [off, addr_add, show 8 * (i / 8) + i % 8 = i by omega] at hb
  rw [hb, e2]
  exact (List.getElem?_eq_getElem _).symm

section
variable [Host] {k : Nat} {rt : Runtime} {S N start deep maxG nl n : Nat} {σ0 σf σ : RtState} {T : Nat}
  {pool wp cell : BitVec 64} {sc : Scratches} {lane : Nat → Array K} {msg : List K} {ps : List Nat} {m0 : MachineData}
  {d1 : DataMem} {X : Tag2.Old} {val : Nat → Nat → K} {cap : Nat} {parts : List (Nat × Nat)}
  {ls : Nat → BitVec 64 × Nat} {bs : List (BitVec 64 × Nat)} {W : BitVec 64 → Prop} {g : Nat → BitVec 64}
  {st1 st : MachineState} {ev tb : BitVec 64}

omit [Host] in
/-- The bytes of a part of the output, and that they lie in it. -/
theorem builtJob_out [Kraken.Labels] {tot : Nat} {bt : BitVec 64} (hn0 : 0 < n) (hr : RunsTo ps (N - deep) ps.length parts)
    {out pl pt : BitVec 64} {i : Nat} (hi : i < parts.length) :
    ((builtJob m0 N deep n ps val tot bt ev tb out pl pt parts).part i).dst = off out (8 * (n * parts[i].1)) ∧
    (builtJob m0 N deep n ps val tot bt ev tb out pl pt parts).outLen i = 8 * (n * parts[i].2) ∧
    8 * (n * parts[i].1) + 8 * (n * parts[i].2) ≤ 8 * (n * ps.length) ∧ 0 < 8 * (n * parts[i].2) := by
  have hm := hr.mem _ (List.getElem_mem hi)
  have hle := hm.le
  have hpos := hm.pos
  have h1 := Nat.mul_le_mul_left n hle
  have h2 := Nat.mul_pos hn0 hpos
  rw [Nat.mul_add] at h1
  refine ⟨by rw [builtJob_part hi]; rfl, ?_, by omega, by omega⟩
  show 8 * (_ * n) = _
  rw [builtJob_part hi]
  simp only [deepPart, List.length_map, List.length_range]
  rw [Nat.mul_comm n]

namespace BtSite
variable (h : BtSite k rt S σ0 σf T pool wp cell sc N start deep maxG nl n lane msg ps m0 d1 X val cap parts ls bs W g
  st1 σ)
include h

omit h in
/-- The job. -/
abbrev job (_ : BtSite k rt S σ0 σf T pool wp cell sc N start deep maxG nl n lane msg ps m0 d1 X val cap parts ls bs W g
    st1 σ) (ev tb : BitVec 64) : BrArgs :=
  builtJob m0 N deep n ps val X.tot X.built ev tb (g 40) (g 24) (g 41) parts

theorem shape : (h.job ev tb).Shape := by
  have hla := h.site.since.disp.1.2.1
  have hR := h.cut.p.1
  have hsort : ps.Pairwise (· ≤ ·) := by
    obtain ⟨-, -, -, -, ev, tb, -, -, -, -, -, -, -, hs, -⟩ := h.site.pre
    exact hs
  have hP : 48 * cap < 2 ^ 63 := Nat.lt_trans (hla.2.2 (partB cap g) (h.site.live _ List.mem_cons_self)).2.2.2.1 (by decide)
  have hL := hla.2.2 (g 24, 8 * ps.length) (h.site.live _ (by simp))
  have hB := hla.2.2 (X.built, 8 * X.tot) (h.site.live _ (by simp))
  have h2 := hR.len
  exact builtJob_shape (m0 := { m0 with dmem := d1 }) h.arm h.deep_le h.N_le h.dim0 h.fits hsort hR.runs h.tot h.tot_lt h.ptr8 hB.2.1 hL.2.2.1 hL.2.1
    (by omega)

/-- **Each part of the output is in the output's block.** -/
theorem out_in {q : BitVec 64} (hq : (h.job ev tb).Out q) : InRange (g 40) (8 * (n * ps.length)) q := by
  obtain ⟨i, hi, hq⟩ := hq
  have hi : i < parts.length := hi
  obtain ⟨h1, h2, h3, -⟩ := builtJob_out (val := val) (tot := X.tot) (bt := X.built) h.arm.n0 h.cut.p.1.runs hi (m0 := m0) (ev := ev) (tb := tb) (out := g 40)
    (pl := g 24) (pt := g 41)
  have hsz := h.arm.size
  rw [h1, h2] at hq
  obtain ⟨j, hj, rfl⟩ := InRange.exists hq
  rw [off, addr_add]
  exact inRange_ofNat (by omega) (by omega)

theorem out_mem : ∀ q, (h.job ev tb).Out q → ∃ b ∈ btL cap n ps X g, InRange b.1 b.2 q := fun _ hq =>
  ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h.out_in hq⟩

/-- **The job's words.** -/
theorem words (hN : NttAt m0.dmem (reg m0 .rsi) ev tb N) : (h.job ev tb).Words st1.data.dmem := by
  have hS := h.site.stack
  have hW := h.arm
  have hA := h.cut
  obtain ⟨hR, -, -⟩ := hA.p
  have hpre := h.site.pre
  have hRt : ProverAsm.Statement.TablesAt m0 S runLayersTables ∧ RegionsRo σ0 m0 S
      (rowsRegions m0 msg.length ps.length ev tb N) (ProverAsm.Statement.tableRegions runLayersTables) := by
    obtain ⟨-, -, -, -, ev', tb', hN', -, -, -, -, -, -, -, -, -, -, -, -, ht, -, -, hR, -⟩ := hpre
    obtain ⟨rfl, rfl⟩ := ProverX64V3Clmul.Ntt.Transform.ntt_unique hN hN'
    exact ⟨ht, hR⟩
  obtain ⟨hmN, hmT⟩ := table_mine h.site.ctx hN hRt.1 hRt.2
  have keepN : ∀ r ∈ nttRegions (reg m0 .rsi) ev tb N, ∀ i < r.2, st1.data.dmem.get? (r.1 + BitVec.ofNat 64 i) =
      m0.dmem.get? (r.1 + BitVec.ofNat 64 i) := fun r hr i hi => by
    have hnw : NoWrap r.1 r.2 := (hRt.2.entry (List.mem_append_left _ (List.mem_append_right _ hr))).1.1
    refine h.site.since.keeps hpre h.site.wr (region_byte hpre hN (r := r) ?_ (inRange_lt hi) (hmN r hr i hi).1)
    rw [rowsRegions, List.cons_append, List.cons_append, List.cons_append, List.tail_cons]
    exact List.mem_append_left _ (List.mem_append_right _ hr)
  have keepT : ∀ t ∈ runLayersTables, ∀ i < t.2.length, st1.data.dmem.get? (addrOf t.1 + BitVec.ofNat 64 i) =
      m0.dmem.get? (addrOf t.1 + BitVec.ofNat 64 i) := fun t ht i hi => by
    refine h.site.since.keeps hpre h.site.wr (region_byte hpre hN (r := (addrOf t.1, t.2.length)) ?_ (inRange_lt hi)
      (hmT t ht i hi).1)
    rw [rowsRegions, List.cons_append, List.cons_append, List.cons_append, List.tail_cons]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩)
  have hkeep : ∀ q, Mine [] σf S { m0 with dmem := d1 } q → st1.data.dmem.get? q = d1.get? q :=
    fun q hq => mine_kept (hW.ctx hS) hA (by decide +kernel) hq
  have hfix := hR.arm.fix
  obtain ⟨hn0, hp0, hcl, hnl, hsz, hpos⟩ := hW.nums
  have hdN := h.deep_le
  have hN63 := h.N_le
  have hRunsLen := hR.runs.length_le
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 608 := base17 (m0 := { m0 with dmem := d1 }) hA
  have hreg0 : (Tag2.dq.envAt k g st1.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 608, 616) := by
    show (Tag2.dq.regions g)[0]? = _
    rw [← h17]
    rfl
  have fw : ∀ (o : Nat) (v : Sym) (y : BitVec 64), (⟨0, o, 8, v⟩ : Write) ∈ Tag2.dq.words → o + 8 ≤ 616 →
      v.eval (Tag2.dq.envAt k g st1.data) = y →
      UsizeAt st1.data.dmem (off (rspOf m0 - BitVec.ofNat 64 608) o) y.toNat := fun o v y hv ho he => by
    rw [← he]
    exact known_usize hA hA.m hv hreg0 ho fun i _ => rfl
  have fn : ∀ (o j v : Nat), (⟨0, o, 8, .var j⟩ : Write) ∈ Tag2.dq.words → o + 8 ≤ 616 → (j, BitVec.ofNat 64 v) ∈
      Tag2.fixB N deep n X ps.length → v < 2 ^ 64 →
      UsizeAt st1.data.dmem (off (rspOf m0 - BitVec.ofNat 64 608) o) v := fun o j v hv ho hj hlt => by
    have h := fw o (.var j) (BitVec.ofNat 64 v) hv ho (hfix _ hj)
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h
  have hb0 : (Tag2.dq.envAt k g st1.data).base 0 = rspOf m0 - BitVec.ofNat 64 608 := Env.base_eq hreg0
  have fp : ∀ (o a : Nat), (⟨0, o, 8, .ptr 0 (a : Int)⟩ : Write) ∈ Tag2.dq.words → o + 8 ≤ 616 →
      UsizeAt st1.data.dmem (off (rspOf m0 - BitVec.ofNat 64 608) o)
        (off (rspOf m0 - BitVec.ofNat 64 608) a).toNat := fun o a hv ho => fw o _ _ hv ho (by
    show (Tag2.dq.envAt k g st1.data).base 0 + BitVec.ofInt 64 (a : Int) = _
    rw [hb0, BitVec.ofInt_natCast])
  have hoo : ∀ (a : BitVec 64) (x y : Nat), off (off a x) y = off a (x + y) := fun a x y => by
    simp only [off, addr_add]
  have ho0 : ∀ a : BitVec 64, off a 0 = a := fun a => BitVec.add_zero a
  have hr9 : (reg m0 .r9, 8 * ps.length) ∈ objs ps msg.length (reg m0 .rcx) { m0 with dmem := d1 } := by
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hreg2 : (Tag2.dq.envAt k g st1.data).base 2 = reg m0 .rsi := by
    rw [Env.base_eq (show (Tag2.dq.envAt k g st1.data).regions[2]? = some (g 4, 48) from rfl)]
    exact hA.fixed.regs .rsi
  have hw64 : n * 2 ^ (N - deep) < 2 ^ 64 := by
    have h1 : 2 ^ (N - deep) ≤ 2 ^ N := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 := Nat.mul_le_mul_left n h1
    have := h.fits
    omega
  have hn64 : n < 2 ^ 64 := hW.cwn.1
  have hcnt64 : parts.length < 2 ^ 64 := by have := hW.cnt_lt; omega
  have hshape := h.shape (ev := ev) (tb := tb)
  have hbnw : NoWrap X.built (8 * X.tot) := (h.site.since.disp.1.2.1.2.2 (X.built, 8 * X.tot) (h.site.live _ (by simp))).2.1
  exact
    { env := fp 96 248 (by decide) (by decide)
      e0 := by rw [ho0]; exact fp 248 144 (by decide) (by decide)
      e8 := by
        show UsizeAt _ (off (off _ 248) 8) _
        rw [hoo]; exact fp 256 152 (by decide) (by decide)
      view0 := by rw [ho0]; exact fw 152 (.var 41) _ (by decide) (by decide) rfl
      view8 := by
        show UsizeAt _ (off (off _ 152) 8) _
        rw [hoo]; exact fw 160 (.lit 1) 1#64 (by decide) (by decide) rfl
      view16 := by
        show UsizeAt _ (off (off _ 152) 16) parts.length
        rw [hoo]
        have h := fw 168 (.var 49) _ (by decide) (by decide) hR.g49
        rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcnt64] at h
      clp := fp 144 496 (by decide) (by decide)
      cl0 := by rw [ho0]; exact fp 496 104 (by decide) (by decide)
      cl8 := by
        show UsizeAt _ (off (off _ 496) 8) _
        rw [hoo]; exact fp 504 240 (by decide) (by decide)
      cl16 := by
        show UsizeAt _ (off (off _ 496) 16) _
        rw [hoo]; exact fp 512 376 (by decide) (by decide)
      log := wordAt_low (fn 104 23 (N - deep) (by decide) (by decide) (by simp [Tag2.fixB]) (by omega))
        (by show N - deep < 256; omega)
      lanes := fn 240 22 n (by decide) (by decide) (by simp [Tag2.fixB]) hn64
      b0 := by rw [ho0]; exact fp 376 224 (by decide) (by decide)
      b8 := by
        show UsizeAt _ (off (off _ 376) 8) _
        rw [hoo]
        exact fw 384 (.ptr 2 0) _ (by decide) (by decide) (by
          show (Tag2.dq.envAt k g st1.data).base 2 + BitVec.ofInt 64 0 = _
          rw [hreg2]; exact BitVec.add_zero _)
      b16 := by
        show UsizeAt _ (off (off _ 376) 16) _
        rw [hoo]; exact fp 392 352 (by decide) (by decide)
      b24 := by
        show UsizeAt _ (off (off _ 376) 24) _
        rw [hoo]; exact fp 400 360 (by decide) (by decide)
      b32 := by
        show UsizeAt _ (off (off _ 376) 32) _
        rw [hoo]; exact fp 408 368 (by decide) (by decide)
      s0 := by rw [ho0]; exact fp 224 264 (by decide) (by decide)
      s8 := by
        show UsizeAt _ (off (off _ 224) 8) _
        rw [hoo]; exact fp 232 552 (by decide) (by decide)
      vec8 := by
        show UsizeAt _ (off (off _ 264) 8) _
        rw [hoo]
        exact fw 272 (.var 71) _ (by decide) (by decide) (hfix (71, X.built) (by simp [Tag2.fixB]))
      vec16 := by
        show UsizeAt _ (off (off _ 264) 16) _
        rw [hoo]
        exact fn 280 72 X.tot (by decide) (by decide) (by simp [Tag2.fixB]) (by have := h.tot_lt; omega)
      sub := fn 552 37 (n * 2 ^ (N - deep)) (by decide) (by decide) (by simp [Tag2.fixB]) hw64
      dim := fn 352 36 N (by decide) (by decide) (by simp [Tag2.fixB]) (by omega)
      deep := fn 368 25 deep (by decide) (by decide) (by simp [Tag2.fixB]) (by omega)
      num := fn 360 22 n (by decide) (by decide) (by simp [Tag2.fixB]) hn64
      table := hN.agree keepN
      tabs := fun t ht' i hi => by
        rw [keepT t ht' i hi]
        exact (hRt.1 t ht').1.1 i hi
      part := fun i hi => by
        have hi' : i < parts.length := hi
        have hP := hR.at_ i hi'
        have hm := hR.runs.mem _ (List.getElem_mem hi')
        have hle := hm.le
        have hmpos := hm.pos
        have hT := hshape.task i hi
        have hsrc : i * (n * 2 ^ (N - deep)) + n * 2 ^ (N - deep) ≤ X.tot := hT.src
        have hps := builtJob_part (m0 := m0) (N := N) (deep := deep) (n := n) (ps := ps) (val := val) (tot := X.tot)
          (bt := X.built) (ev := ev) (tb := tb) (out := g 40) (pl := g 24) (pt := g 41) hi'
        have hlen : ((h.job ev tb).part i).live.length = parts[i].2 := by
          rw [hps]; simp [deepPart]
        have hcnt := hW.cnt_lt
        have hrl : parts[i].2 < 2 ^ 64 := by omega
        have hnr : n * parts[i].2 < 2 ^ 64 := by
          have := Nat.mul_le_mul_left n (show parts[i].2 ≤ ps.length by omega)
          omega
        have hw' : ∀ (u : Nat) (hu : u < 6) (v : Nat),
            ((partW (g 40) (reg m0 .r9) (g 24) n parts[i]).getD u 0).toNat = v →
            UsizeAt st1.data.dmem (off (off (g 41) (48 * i)) (8 * u)) v := fun u hu v hv => hv ▸ hP u hu
        have hmod : ∀ {v : Nat}, v < 2 ^ 64 → (BitVec.ofNat 64 v).toNat = v := fun h => by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
        refine
          { dst := by rw [hps]; exact hw' 0 (by decide) _ rfl
            dstLen := by rw [hps]; exact hw' 1 (by decide) _ (hmod hnr)
            run := by rw [hps]; exact hw' 2 (by decide) _ rfl
            runLen := by rw [hps]; exact hw' 3 (by decide) _ (hmod hrl)
            lp := by rw [hps]; exact hw' 4 (by decide) _ rfl
            liveLen := by rw [hlen]; exact hw' 5 (by decide) _ (hmod hrl)
            pos := ?_
            live := ?_
            src := ?_ }
        · rw [hps]
          show UsizeAt _ (off (reg m0 .r9) (8 * parts[i].1)) (ps.getD parts[i].1 0)
          have hlt : parts[i].1 < ps.length := by omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
          refine ProverAsm.Bus.X64.UsizeAt.of_eq (hW.pos _ hlt) fun u hu => ?_
          show st1.data.dmem.get? (off (reg m0 .r9) _ + BitVec.ofNat 64 u) = _
          rw [off, addr_add]
          exact hkeep _ (hW.mine hS hr9 (by show _ < 8 * ps.length; omega))
        · intro j hj
          have hj' : j < parts[i].2 := by rwa [hlen] at hj
          have hlow := hR.arm.low (parts[i].1 + j) (by omega)
          have hlv : ((h.job ev tb).part i).live[j] = ps.getD (parts[i].1 + j) 0 % 2 ^ (N - deep) := by
            simp [hps, deepPart]
          have hlp : ((h.job ev tb).part i).lp = off (g 24) (8 * parts[i].1) := by rw [hps]; rfl
          rw [hlv, hlp, hoo, ← Nat.mul_add]
          exact hlow
        · have hwl : ((h.job ev tb).ys i).length = n * 2 ^ (N - deep) := hT.ys
          have hb64 : X.built.toNat + 8 * X.tot ≤ 2 ^ 64 := hbnw
          have hw0 : 0 < 8 * (n * 2 ^ (N - deep)) := by
            have := Nat.mul_pos hW.n0 (Nat.two_pow_pos (N - deep)); omega
          refine ksAt_of_words (a := off X.built (8 * (i * (n * 2 ^ (N - deep))))) ?_ fun j hj => ?_
          · rw [hwl]
            exact (sub_range hbnw (o := 8 * (i * (n * 2 ^ (N - deep)))) (c := 8 * (n * 2 ^ (N - deep))) (by omega) hw0).1
          · rw [hwl] at hj
            have hjd : j / n < 2 ^ (N - deep) := Nat.div_lt_of_lt_mul hj
            have hr : i * 2 ^ (N - deep) + j / n < parts.length * 2 ^ (N - deep) := by
              have h1 := Nat.mul_le_mul_right (2 ^ (N - deep)) hi'
              rw [Nat.succ_mul] at h1
              omega
            have hb := h.rows _ hr _ (Nat.mod_lt j hW.n0)
            have ey : ((h.job ev tb).ys i).getD j 0 = val (i * 2 ^ (N - deep) + j / n) (j % n) := by
              show ((List.range (n * 2 ^ (N - deep))).map _).getD j 0 = _
              rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
              rfl
            have ea : (i * 2 ^ (N - deep) + j / n) * n + j % n = i * (n * 2 ^ (N - deep)) + j := by
              rw [Nat.add_mul, Nat.add_assoc, show j / n * n + j % n = j by rw [Nat.mul_comm]; exact Nat.div_add_mod _ _]
              congr 1
              rw [Nat.mul_assoc, Nat.mul_comm n]
            rw [ey, hoo, ← Nat.mul_add, ← ea]
            exact hb }

/-- **A part of a block that is not the output's** is the claims' to read. -/
theorem part_ok {nt : Nat} {b : BitVec 64 × Nat} (hb : b ∈ btL cap n ps X g) (hne : b ≠ outB n ps.length g) {o c : Nat}
    (h0 : 0 < c) (hle : o + c ≤ b.2) : NoWrap (off b.1 o) c ∧ ∀ q, InRange (off b.1 o) c q →
      (h.site.call nt).Reads br2Site (h.job ev tb).Out q := by
  have hla := h.site.since.disp.1.2.1
  have hoB : outB n ps.length g ∈ btL cap n ps X g := List.mem_cons_of_mem _ List.mem_cons_self
  obtain ⟨e1, -, e3⟩ := sub_range (hla.2.2 b (h.site.live b hb)).2.1 hle h0
  exact ⟨e1, fun q hq => .inr (h.site.farBlock hb (e3 q hq) fun ho =>
    live_not_both hla (h.site.live b hb) (h.site.live _ hoB) hne (e3 q hq) (h.out_in ho))⟩

/-- **The job's regions are the claims' to read.** -/
theorem rs_ok {nt : Nat} (hN : NttAt m0.dmem (reg m0 .rsi) ev tb N) :
    ∀ r ∈ (h.job ev tb).rs, NoWrap r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q →
      (h.site.call nt).Reads br2Site (h.job ev tb).Out q := by
  have hC := h.site.ctx
  have hsh := h.shape (ev := ev) (tb := tb)
  have hO := h.out_mem (ev := ev) (tb := tb)
  have hnd := h.nodup
  simp only [btL, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨n1, -⟩, ⟨n2, n3, -⟩, -⟩ := hnd
  have hR : ProverAsm.Statement.TablesAt m0 S runLayersTables ∧ RegionsRo σ0 m0 S
      (rowsRegions m0 msg.length ps.length ev tb N) (ProverAsm.Statement.tableRegions runLayersTables) := by
    obtain ⟨-, -, -, -, ev', tb', hN', -, -, -, -, -, -, -, -, -, -, -, -, ht, -, -, hR, -⟩ := h.site.pre
    obtain ⟨rfl, rfl⟩ := ProverX64V3Clmul.Ntt.Transform.ntt_unique hN hN'
    exact ⟨ht, hR⟩
  obtain ⟨hmN, hmT⟩ := table_mine hC hN hR.1 hR.2
  have fr : ∀ o c, 0 < c → 16 ≤ o → o + c ≤ 616 →
      (∀ x ∈ br2Site.wr ++ br2Site.pre, 0 < x.2 ∧ x.1 + x.2 ≤ 616 ∧ (x.1 + x.2 ≤ o ∨ o + c ≤ x.1)) →
      NoWrap (off (rspOf m0 - BitVec.ofNat 64 608) o) c ∧ ∀ q, InRange (off (rspOf m0 - BitVec.ofNat 64 608) o) c q →
        (h.site.call nt).Reads br2Site (h.job ev tb).Out q := fun o c h0 h1 h2 h3 => h.site.frame h0 h1 h2 h3
  have rgn : ∀ r ∈ (rowsRegions m0 msg.length ps.length ev tb N ++
      ProverAsm.Statement.tableRegions runLayersTables).tail, (∀ i < r.2, Mine [] σ0 S m0 (r.1 + BitVec.ofNat 64 i)) →
      NoWrap r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → (h.site.call nt).Reads br2Site (h.job ev tb).Out q := fun r hr hm => by
    obtain ⟨h1, h2⟩ := h.site.region hO hN hr fun i hi => (hm i hi).1
    exact ⟨h1, fun q hq => .inr (h2 q hq)⟩
  have hruns := h.cut.p.1.runs
  have hlenC := h.cut.p.1.len
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact fr 96 8 (by decide) (by decide) (by decide) (by decide)
    · exact fr 248 16 (by decide) (by decide) (by decide) (by decide)
    · exact fr 152 24 (by decide) (by decide) (by decide) (by decide)
    · exact fr 144 8 (by decide) (by decide) (by decide) (by decide)
    · exact fr 496 24 (by decide) (by decide) (by decide) (by decide)
    · exact fr 104 1 (by decide) (by decide) (by decide) (by decide)
    · exact fr 240 8 (by decide) (by decide) (by decide) (by decide)
    · exact fr 376 40 (by decide) (by decide) (by decide) (by decide)
    · exact fr 224 16 (by decide) (by decide) (by decide) (by decide)
    · exact fr 264 24 (by decide) (by decide) (by decide) (by decide)
    · exact fr 552 8 (by decide) (by decide) (by decide) (by decide)
    · exact fr 352 8 (by decide) (by decide) (by decide) (by decide)
    · exact fr 368 8 (by decide) (by decide) (by decide) (by decide)
    · exact fr 360 8 (by decide) (by decide) (by decide) (by decide)
    · refine ⟨h.site.more.scratchIndex.2.1, fun q hq => ?_⟩
      obtain ⟨h1, h2⟩ := h.site.more.ro (addrOf scratchTlsIndexLabel, 16)
        (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)) q hq
      exact .inr (h.site.far hO h1 h2)
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · have hx : (∀ i < r.2, Mine [] σ0 S m0 (r.1 + BitVec.ofNat 64 i)) ∧
          r ∈ (rowsRegions m0 msg.length ps.length ev tb N ++
            ProverAsm.Statement.tableRegions runLayersTables).tail := by
        rw [rowsRegions, List.cons_append, List.cons_append, List.cons_append, List.tail_cons]
        rcases List.mem_append.mp hr with hr | hr
        · exact ⟨hmN r hr, List.mem_append_left _ (List.mem_append_right _ hr)⟩
        · obtain ⟨t, ht', rfl⟩ := List.mem_map.mp hr
          exact ⟨hmT t ht', List.mem_append_right _ hr⟩
      exact rgn r hx.2 hx.1
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
      have hi : i < parts.length := List.mem_range.mp hi
      exact h.part_ok (b := partB cap g) List.mem_cons_self n1 (o := 48 * i) (c := 48) (by show 0 < 48; decide) (by show _ ≤ 48 * cap; omega)
  · obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
    have hi : i < parts.length := List.mem_range.mp hi
    have hps := builtJob_part (m0 := m0) (N := N) (deep := deep) (n := n) (ps := ps) (val := val) (tot := X.tot)
      (bt := X.built) (ev := ev) (tb := tb) (out := g 40) (pl := g 24) (pt := g 41) hi
    have hm := hruns.mem _ (List.getElem_mem hi)
    have hle := hm.le
    have hpos := hm.pos
    have hT := hsh.task i hi
    have hlen : ((h.job ev tb).part i).live.length = parts[i].2 := by rw [hps]; simp [deepPart]
    have hword : 0 < n * 2 ^ (N - deep) := Nat.mul_pos h.arm.n0 (Nat.two_pow_pos _)
    have hsrc : i * (n * 2 ^ (N - deep)) + n * 2 ^ (N - deep) ≤ X.tot := hT.src
    unfold BrArgs.taskRs at hr
    rw [hlen] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · rw [show ((h.job ev tb).part i).run = off (reg m0 .r9) (8 * parts[i].1) by rw [hps]; rfl]
      obtain ⟨g1, g2⟩ := rgn (reg m0 .r9, 8 * ps.length) (by
        rw [rowsRegions, List.cons_append, List.cons_append, List.cons_append, List.tail_cons]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))) fun i hi => by
        have hb := region_byte h.site.pre hN (r := (reg m0 .r9, 8 * ps.length)) (by
          rw [rowsRegions, List.cons_append, List.cons_append, List.cons_append, List.tail_cons]
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))) (inRange_lt hi)
          (h.arm0.mapped _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) i hi)
        exact hb.mine
      obtain ⟨e1, -, e3⟩ := sub_range g1 (o := 8 * parts[i].1) (c := 8) (by show _ ≤ 8 * ps.length; omega) (by decide)
      exact ⟨e1, fun q hq => g2 q (e3 q hq)⟩
    · rw [show ((h.job ev tb).part i).lp = off (g 24) (8 * parts[i].1) by rw [hps]; rfl]
      exact h.part_ok (b := (g 24, 8 * ps.length)) (by simp) (fun he => n2 he.symm) (by omega)
        (by show _ ≤ 8 * ps.length; omega)
    · exact h.part_ok (b := (X.built, 8 * X.tot)) (o := 8 * (i * (n * 2 ^ (N - deep))))
        (c := 8 * (n * 2 ^ (N - deep))) (by simp) (fun he => n3 he.symm) (by omega) (by show _ ≤ 8 * X.tot; omega)

/-- **The job at the site.** -/
theorem brJob {kb ka kf kr N0 : Nat} (hN : NttAt m0.dmem (reg m0 .rsi) ev tb N)
    (hkb : NativeRustcX64.Placed (ProverX64V3Clmul.Ntt.BuiltRows.Arm.built).code kb)
    (hka : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf)
    (hkr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr)
    (hlay : ProverAsm.Commit.X64.RunLayers.Wide.RunLayersLive N0)
    (hent : Kraken.label! br2Site.tramp = Host.addrOf (kb + 0)) :
    BrJob br2Site (h.site.call parts.length) (h.job ev tb) kb ka kf kr N0 := by
  have hrs := h.rs_ok (nt := parts.length) hN
  have hT : ProverAsm.Statement.TablesAt m0 S runLayersTables := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ht, -⟩ := h.site.pre
    exact ht
  have hruns := h.cut.p.1.runs
  have hsz := h.arm.size
  have hO : NoWrap (g 40) (8 * (n * ps.length)) := (h.site.since.disp.1.2.1.2.2 (outB n ps.length g)
    (h.site.live _ (List.mem_cons_of_mem _ List.mem_cons_self))).2.1
  have hix := h.site.more.ro (addrOf scratchTlsIndexLabel, 16)
    (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have out := fun i (hi : i < parts.length) => builtJob_out (val := val) (tot := X.tot) (bt := X.built) h.arm.n0 hruns hi
    (m0 := m0) (ev := ev) (tb := tb) (out := g 40) (pl := g 24) (pt := g 41)
  have hlt : ∀ i j (hi : i < parts.length) (hj : j < parts.length), i < j →
      8 * (n * parts[i].1) + 8 * (n * parts[i].2) ≤ 8 * (n * parts[j].1) := fun i j hi hj hij => by
    have := Nat.mul_le_mul_left n (List.pairwise_iff_getElem.mp hruns.before.2 i j hi hj hij)
    rw [Nat.mul_add] at this
    omega
  exact
    { code := hkb
      reserve := hka
      grow := hkf
      register := hkr
      layers := hlay
      entry := hent
      data := rfl
      cnt := rfl
      shape := h.shape
      nw := fun r hr => (hrs r hr).1
      aligned := fun t ht => (hT t ht).1.2
      words := h.words hN
      reads := fun q ⟨r, hr, hq⟩ => (hrs r hr).2 q hq
      outNw := fun i hi => by
        obtain ⟨e1, e2, hle, h0⟩ := out i hi
        rw [e1, e2]
        exact (sub_range hO hle h0).1
      outApart := fun i hi j hj hne q hqi hqj => by
        obtain ⟨e1, e2, hle, h0⟩ := out i hi
        obtain ⟨e1', e2', hle', h0'⟩ := out j hj
        rw [e1, e2] at hqi
        rw [e1', e2'] at hqj
        obtain ⟨g1, g2, -⟩ := sub_range hO hle h0
        obtain ⟨g1', g2', -⟩ := sub_range hO hle' h0'
        rw [NativeRustcX64.Sym.inRange_iff g1, g2] at hqi
        rw [NativeRustcX64.Sym.inRange_iff g1', g2'] at hqj
        rcases Nat.lt_or_gt_of_ne hne with hij | hij
        · have := hlt i j hi hj hij; omega
        · have := hlt j i hj hi hij; omega
      tls := by
        refine ⟨fun j hj => (h.site.since.byte h.site.pre (hix _ (inRange_ofNat hj (by show 16 ≤ 2 ^ 64; decide))).1).1,
          h.site.more.scratchIndex.2.1, h.site.more.scratchIndex.2.2.of_agree fun j hj =>
            h.site.since.keeps h.site.pre h.site.wr (hix _ ?_).1⟩
        rw [BitVec.add_assoc]
        show InRange _ _ (_ + (BitVec.ofNat 64 8 + BitVec.ofNat 64 j))
        rw [← BitVec.ofNat_add]
        exact inRange_ofNat (by show 8 + j < 16; omega) (by show 16 ≤ 2 ^ 64; decide)
      dtp := h.site.more.dtpoff
      cxa := h.site.more.cxa
      small := by
        have := h.small
        show (n * 2 ^ (N - deep) + 7) / 8 < 2 ^ 55
        omega }

/-- **The words of the frame that the code reads back.** -/
theorem pre : Br2Pre (h.site.call parts.length) st1.data := by
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 608 := base17 (m0 := { m0 with dmem := d1 }) h.cut
  have hreg0 : (Tag2.dq.envAt k g st1.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 608, 616) := by
    show (Tag2.dq.regions g)[0]? = _
    rw [← h17]
    rfl
  have hcnt : 8 * ps.length < 2 ^ 64 := h.arm.cnt_lt
  have fw : ∀ (r : Reg64) (o j : Nat), Tag2.dq.S.reg r = some (.var j) → (⟨0, o, 8, .var j⟩ : Write) ∈ Tag2.dq.words →
      o + 8 ≤ 616 → WordAt st1.data.dmem (off (rspOf m0 - BitVec.ofNat 64 608) o) 8 (reg st1.data r).toNat :=
    fun r o j hr hw ho => by
      rw [show reg st1.data r = _ from h.cut.m.regs r _ hr]
      exact ProverAsm.Bus.X64.wordAt_of_usizeAt (known_usize h.cut h.cut.m (o := o) (v := .var j) hw hreg0 ho fun i _ => rfl)
  refine ⟨?_, fw .r13 16 24 (by decide +kernel) (by decide) (by decide), fw .r15 56 70 (by decide +kernel) (by decide) (by decide),
    fw .r14 64 73 (by decide +kernel) (by decide) (by decide), ?_⟩
  · exact ((h.cut.m.regs .r14 (.var 73) (by decide +kernel)).trans (h.cut.p.1.arm.fix (73, X.it) (by simp [Tag2.fixB]))).trans h.it
  · have hv : reg st1.data .rbp = BitVec.ofNat 64 ps.length :=
      (h.cut.m.regs .rbp (.var 55) (by decide +kernel)).trans h.cut.p.2.1
    rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    show WordAt _ (off (rspOf m0 - BitVec.ofNat 64 608) 616) 8 _
    rw [AtJob.arg_addr]
    exact h.arm0.cnt.of_agree fun j hj => h.site.since.keeps h.site.pre h.site.wr
      (h.site.more.argByte _ (inRange_ofNat hj (by decide)))

/-- **The dispatch runs** from 2024 to 2161, or to a failed allocation, or to the C library's `abort` where a claim on a worker registers a destructor. -/
theorem run {kb ka kf kr N0 Sd Sc : Nat} (hp : Placed code k) (hN : NttAt m0.dmem (reg m0 .rsi) ev tb N)
    (hE : RowsEnv rt S cell (sc.tbs 0) sc.off ka kf kr N0 Sd Sc)
    (hkb : NativeRustcX64.Placed (ProverX64V3Clmul.Ntt.BuiltRows.Arm.built).code kb)
    (hent : Kraken.label! br2Site.tramp = Host.addrOf (kb + 0)) :
    Eventually (step1 Host.exe) (fun st => (AllocAbort st ∨ LibAbort st) ∨
      Br2At (h.site.call parts.length) (h.job ev tb) k 2161 0 st1.data st) st1 := by
  have hcnt := h.arm.cnt_lt
  have hR := h.cut.p.1
  have hlen := hR.runs.length_le
  have hpos : 1 ≤ parts.length := by
    obtain ⟨u, hu, -⟩ := hR.runs.cover 0 h.arm.ps0
    omega
  have hO := h.out_mem (ev := ev) (tb := tb)
  have hP : 48 * cap < 2 ^ 63 :=
    Nat.lt_trans (h.site.since.disp.1.2.1.2.2 (partB cap g) (h.site.live _ List.mem_cons_self)).2.2.2.1 (by decide)
  have h2 := hR.len
  refine (ProverX64V3Clmul.Ntt.RowsDisp.br2_dispatch hp (h.site.site (by omega) (by decide +kernel))
    (h.site.since.taskOk h.site.pre h.site.more)
    (h.brJob hN hkb hE.reserve hE.grow hE.register hE.layers hent) (h.site.outOk hO) (h.site.outRo (by decide +kernel) hO)
    (h.site.argOk hO) (h.site.since.headOk h.site.pre h.site.more h.site.wr).zero hpos
    hE.claimStack hE.budget hE.layersStack hE.lib hE.drain h.cut.pc rfl ?_ hR.arm.df ?_ h.pre).mono
      fun st hst => hst.imp (.imp_left fun hc => ProverX64V3Clmul.Runtime.AllocAbort.of_stop (hc.alloc ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls_exits)) id
  · refine (h.cut.m.regs .rsp (.ptr 0 8) rfl).trans ?_
    show (Tag2.dq.envAt k g st1.data).base 0 + BitVec.ofInt 64 8 = rspOf m0 - BitVec.ofNat 64 608 + 8#64
    rw [Env.base_eq (show (Tag2.dq.envAt k g st1.data).regions[0]? = some (g 17, 616) from rfl),
      show g 17 = rspOf m0 - BitVec.ofNat 64 608 from base17 (m0 := { m0 with dmem := d1 }) h.cut]
    rfl
  · have hv : reg st1.data .r12 = BitVec.ofNat 64 parts.length := (h.cut.m.regs .r12 (.var 49) rfl).trans hR.g49
    rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rfl

end BtSite

end

#guard_axioms BtSite.words
#guard_axioms BtSite.run

end

end ProverAsm.Commit.X64.Rows
