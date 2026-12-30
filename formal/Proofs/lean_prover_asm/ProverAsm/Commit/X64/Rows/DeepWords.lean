module

public import ProverAsm.Commit.X64.Rows.DeepArm
public import ProverAsm.Commit.X64.RegionsRo

/-!
# The job of `rows` for a codeword kept before its deep layers: its words in memory

`deepJob_words`: at 1386, memory holds what the closure of `built_rows` reads (`BrArgs.Words`). The words of the
closure's captures are in the frame. The rest is as at the entry, or in the three blocks.
-/

namespace ProverAsm.Commit.X64.Rows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Term
open ProverX64V3Clmul.Ntt.BuiltRows (BrArgs)

set_option Elab.async false

@[expose] public section

/-- The low byte of a small `usize`. -/
theorem wordAt_low {d : DataMem} {a : BitVec 64} {v : Nat} (h : UsizeAt d a v) (hv : v < 256) : WordAt d a 1 v := by
  have hb := ProverAsm.Bus.X64.bytes_of_usizeAt h 0 (by decide)
  refine ⟨fun i hi => ?_, ?_⟩
  · obtain rfl : i = 0 := by omega
    rw [hb]; rfl
  · unfold wordOf
    rw [List.range_one, List.map_singleton, List.sum_singleton, hb, Option.getD_some, Nat.pow_zero, Nat.mul_one]
    show (UInt8.ofNat ((BitVec.ofNat 64 v).toNat / 2 ^ (8 * 0))).toNat = v
    rw [UInt8.toNat_ofNat', BitVec.toNat_ofNat]
    omega

/-- A window of words. -/
theorem ksAt_window {d : DataMem} {w : BitVec 64} {xs : List K} (h : KsAt d w xs) {o c : Nat} (ho : o + c ≤ xs.length) :
    KsAt d (off w (8 * o)) ((List.range c).map fun j => xs.getD (o + j) 0) := by
  have hnw : w.toNat + 8 * xs.length ≤ 2 ^ 64 := h.1
  have hlen : ((List.range c).map fun j => xs.getD (o + j) 0).length = c := by simp
  refine ⟨?_, fun i hi => ?_⟩
  · rw [hlen]
    show (w + BitVec.ofNat 64 (8 * o)).toNat + 8 * c ≤ 2 ^ 64
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod]
    have := Nat.mod_le (w.toNat + 8 * o) (2 ^ 64)
    omega
  · have hi' : i < 8 * c := by rwa [Twiddle.length_flatMap_toBytes, hlen] at hi
    have e1 := Twiddle.getElem?_flatMap_toBytes ((List.range c).map fun j => xs.getD (o + j) 0) (i / 8) (i % 8)
      (by rw [hlen]; omega) (Nat.mod_lt _ (by decide))
    have e2 := Twiddle.getElem?_flatMap_toBytes xs (o + i / 8) (i % 8) (by omega) (Nat.mod_lt _ (by decide))
    have e3 : ((List.range c).map fun j => xs.getD (o + j) 0).getD (i / 8) 0 = xs.getD (o + i / 8) 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
      rfl
    rw [e3, ← e2, show 8 * (i / 8) + i % 8 = i by omega, List.getElem?_eq_getElem hi,
      show 8 * (o + i / 8) + i % 8 = 8 * o + i by omega,
      List.getElem?_eq_getElem (by rw [Twiddle.length_flatMap_toBytes]; omega)] at e1
    rw [off, addr_add, h.2 (8 * o + i) (by rw [Twiddle.length_flatMap_toBytes]; omega), ← e1]

section
variable [Host] {k : Nat} {rt : Runtime} {S N start deep n : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell : BitVec 64} {sc : Scratches} {lane : Nat → Array K} {msg : List K} {ps : List Nat} {xs : List K}
  {w ev tb : BitVec 64} {m0 : MachineData} {cap : Nat} {parts : List (Nat × Nat)} {g : Nat → BitVec 64}
  {st1 : MachineState}

/-- **The table and the read-only tables are the function's to read.** -/
theorem table_mine (hC : Ctx 608 S [] σ0 m0) (hN : NttAt m0.dmem (reg m0 .rsi) ev tb N)
    (ht : ProverAsm.Statement.TablesAt m0 S runLayersTables)
    (hr : RegionsRo σ0 m0 S
      (rowsRegions m0 msg.length ps.length ev tb N) (ProverAsm.Statement.tableRegions runLayersTables)) :
    (∀ r ∈ nttRegions (reg m0 .rsi) ev tb N, ∀ i < r.2, Mine [] σ0 S m0 (r.1 + BitVec.ofNat 64 i)) ∧
    ∀ t ∈ runLayersTables, ∀ i < t.2.length, Mine [] σ0 S m0 (addrOf t.1 + BitVec.ofNat 64 i) := by
  refine ⟨fun r hr' i hi => ?_, fun t ht' i hi => ?_⟩
  · obtain ⟨h1, h2, -⟩ := hr.entry (r := r) (List.mem_append_left _ (List.mem_append_right _ hr'))
    refine mine_of_region hC (fun j hj => ?_) h1 h2 (fun _ _ => not_inRegions_nil) hi
    have hks : ∀ {a : BitVec 64} {l : List K}, KsAt m0.dmem a l → ∀ j < 8 * l.length,
        (m0.dmem.get? (a + BitVec.ofNat 64 j)).isSome := fun {a l} h j hj => by
      rw [h.2 j (by rw [Twiddle.length_flatMap_toBytes]; exact hj)]; rfl
    simp only [nttRegions, List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl
    · exact RunLayers.ntt_mapped hN j hj
    · exact hks hN.1.2 j hj
    · refine hks hN.2.2 j ?_
      rw [RunLayers.length_nttTables]
      have : j < tableBytes * N := hj
      unfold tableBytes at this
      omega
  · obtain ⟨h1, h2, -⟩ := hr.entry (r := (addrOf t.1, t.2.length))
      (List.mem_append_right _ (List.mem_map.mpr ⟨t, ht', rfl⟩))
    refine mine_of_region hC (fun j hj => ?_) h1 h2 (fun _ _ => not_inRegions_nil) hi
    have h := (ht t ht').1.1 j hj
    show (m0.dmem.get? ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 j)).isSome
    rw [h]; rfl

/-- **The job's words at 1386.** -/
theorem deepJob_words (hS : 608 ≤ S) (hW : Before rt S σ0 N start deep n lane ps xs w m0)
    (hN : NttAt m0.dmem (reg m0 .rsi) ev tb N) (ht : ProverAsm.Statement.TablesAt m0 S runLayersTables)
    (hr : RegionsRo σ0 m0 S
      (rowsRegions m0 msg.length ps.length ev tb N) (ProverAsm.Statement.tableRegions runLayersTables))
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) dq (AtDn rt σ0 m0 N deep n ps cap parts) g st1 (rtRel σ0.own))
    (hshape : (deepJob m0 N deep n ps xs w ev tb (g 40) (g 24) (g 41) parts).Shape) :
    (deepJob m0 N deep n ps xs w ev tb (g 40) (g 24) (g 41) parts).Words st1.data.dmem := by
  have hC := hW.ctx hS
  have hc : Std1 dq = true := by decide +kernel
  obtain ⟨hR, -, -⟩ := hA.p
  have hkeep : ∀ q, Mine [] σ0 S m0 q → st1.data.dmem.get? q = m0.dmem.get? q :=
    fun q hq => mine_kept hC hA (std1_dirty hc) hq
  obtain ⟨hmN, hmT⟩ := table_mine hC hN ht hr
  have hfix := hR.arm.fix
  obtain ⟨hn0, hp0, hcl, hnl, hsz, hpos⟩ := hW.toArmPre.nums
  have hdN := hW.deep_le
  have hN63 := hW.N_le
  have hRunsLen := hR.runs.length_le
  -- the frame's words
  have hreg0 : (dq.envAt k g st1.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 608, 616) := by
    show (dq.regions g)[0]? = _
    rw [← base17 hA]
    rfl
  have fw : ∀ (o : Nat) (v : Sym) (y : BitVec 64), (⟨0, o, 8, v⟩ : Write) ∈ dq.words → o + 8 ≤ 616 →
      v.eval (dq.envAt k g st1.data) = y →
      UsizeAt st1.data.dmem (off (rspOf m0 - BitVec.ofNat 64 608) o) y.toNat := fun o v y hv ho he => by
    rw [← he]
    exact known_usize hA hA.m hv hreg0 ho fun i _ => rfl
  have fn : ∀ (o j v : Nat), (⟨0, o, 8, .var j⟩ : Write) ∈ dq.words → o + 8 ≤ 616 → (j, BitVec.ofNat 64 v) ∈
      fixB N deep n ps.length → v < 2 ^ 64 →
      UsizeAt st1.data.dmem (off (rspOf m0 - BitVec.ofNat 64 608) o) v := fun o j v hv ho hj hlt => by
    have h := fw o (.var j) (BitVec.ofNat 64 v) hv ho (hfix _ hj)
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h
  have hb0 : (dq.envAt k g st1.data).base 0 = rspOf m0 - BitVec.ofNat 64 608 := Env.base_eq hreg0
  have fp : ∀ (o a : Nat), (⟨0, o, 8, .ptr 0 (a : Int)⟩ : Write) ∈ dq.words → o + 8 ≤ 616 →
      UsizeAt st1.data.dmem (off (rspOf m0 - BitVec.ofNat 64 608) o)
        (off (rspOf m0 - BitVec.ofNat 64 608) a).toNat := fun o a hv ho => fw o _ _ hv ho (by
    show (dq.envAt k g st1.data).base 0 + BitVec.ofInt 64 (a : Int) = _
    rw [hb0, BitVec.ofInt_natCast])
  have hoo : ∀ (a : BitVec 64) (x y : Nat), off (off a x) y = off a (x + y) := fun a x y => by
    simp only [off, addr_add]
  have ho0 : ∀ a : BitVec 64, off a 0 = a := fun a => BitVec.add_zero a
  -- words of the entry
  have hobj : ∀ r ∈ objs ps xs.length w m0, ∀ (o v : Nat), o + 8 ≤ r.2 → UsizeAt m0.dmem (off r.1 o) v →
      UsizeAt st1.data.dmem (off r.1 o) v := fun r hr o v ho hv => UsizeAt.of_eq hv fun i hi => by
    rw [off, addr_add]
    exact hkeep _ (hW.mine hS hr (by omega))
  have hcw : (reg m0 .rdx, 72) ∈ objs ps xs.length w m0 := by simp [objs]
  have hr9 : (reg m0 .r9, 8 * ps.length) ∈ objs ps xs.length w m0 := by simp [objs]
  have hks : KsAt st1.data.dmem w xs := ⟨hW.words.1, fun i hi => by
    rw [hkeep _ (hW.mine hS (x := (w, 8 * xs.length)) (by simp [objs]) (by
      rwa [Twiddle.length_flatMap_toBytes] at hi))]
    exact hW.words.2 i hi⟩
  have hreg2 : (dq.envAt k g st1.data).base 2 = reg m0 .rsi := by
    rw [Env.base_eq (show (dq.envAt k g st1.data).regions[2]? = some (g 4, 48) from rfl)]
    exact hA.fixed.regs .rsi
  have hreg3 : (dq.envAt k g st1.data).base 3 = reg m0 .rdx := by
    rw [Env.base_eq (show (dq.envAt k g st1.data).regions[3]? = some (g 3, 72) from rfl)]
    exact hA.fixed.regs .rdx
  have hw64 : n * 2 ^ (N - deep) < 2 ^ 64 := by
    have h1 : 2 ^ (N - deep) ≤ 2 ^ N := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 := Nat.mul_le_mul_left n h1
    have := hW.fits
    omega
  have hn64 : n < 2 ^ 64 := hW.cwn.1
  have hcnt64 : parts.length < 2 ^ 64 := by have := hW.cnt_lt; omega
  exact
    { env := fp 224 112 (by decide) (by decide)
      e0 := by rw [ho0]; exact fp 112 96 (by decide) (by decide)
      e8 := by
        show UsizeAt _ (off (off _ 112) 8) _
        rw [hoo]; exact fp 120 152 (by decide) (by decide)
      view0 := by rw [ho0]; exact fw 152 (.var 41) _ (by decide) (by decide) rfl
      view8 := by
        show UsizeAt _ (off (off _ 152) 8) _
        rw [hoo]; exact fw 160 (.lit 1) 1#64 (by decide) (by decide) rfl
      view16 := by
        show UsizeAt _ (off (off _ 152) 16) parts.length
        rw [hoo]
        have h := fw 168 (.var 49) _ (by decide) (by decide) hR.g49
        rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcnt64] at h
      clp := fp 96 496 (by decide) (by decide)
      cl0 := by rw [ho0]; exact fp 496 144 (by decide) (by decide)
      cl8 := by
        show UsizeAt _ (off (off _ 496) 8) _
        rw [hoo]; exact fp 504 104 (by decide) (by decide)
      cl16 := by
        show UsizeAt _ (off (off _ 496) 16) _
        rw [hoo]; exact fp 512 376 (by decide) (by decide)
      log := wordAt_low (fn 144 23 (N - deep) (by decide) (by decide) (by simp [fixB]) (by omega))
        (by show N - deep < 256; omega)
      lanes := fn 104 22 n (by decide) (by decide) (by simp [fixB]) hn64
      b0 := by rw [ho0]; exact fp 376 248 (by decide) (by decide)
      b8 := by
        show UsizeAt _ (off (off _ 376) 8) _
        rw [hoo]
        exact fw 384 (.ptr 2 0) _ (by decide) (by decide) (by
          show (dq.envAt k g st1.data).base 2 + BitVec.ofInt 64 0 = _
          rw [hreg2]; exact BitVec.add_zero _)
      b16 := by
        show UsizeAt _ (off (off _ 376) 16) _
        rw [hoo]; exact fp 392 360 (by decide) (by decide)
      b24 := by
        show UsizeAt _ (off (off _ 376) 24) _
        rw [hoo]; exact fp 400 368 (by decide) (by decide)
      b32 := by
        show UsizeAt _ (off (off _ 376) 32) _
        rw [hoo]; exact fp 408 240 (by decide) (by decide)
      s0 := by
        rw [ho0]
        exact fw 248 (.ptr 3 48) _ (by decide) (by decide) (by
          show (dq.envAt k g st1.data).base 3 + BitVec.ofInt 64 48 = _
          rw [hreg3]; rfl)
      s8 := by
        show UsizeAt _ (off (off _ 248) 8) _
        rw [hoo]; exact fp 256 352 (by decide) (by decide)
      vec8 := by
        show UsizeAt _ (off (off _ 48) 8) _
        rw [hoo]; exact hobj _ hcw 56 _ (by show 64 ≤ 72; decide) hW.cwPtr
      vec16 := by
        show UsizeAt _ (off (off _ 48) 16) _
        rw [hoo]; exact hobj _ hcw 64 _ (by show 72 ≤ 72; decide) hW.cwLen
      sub := fn 352 37 (n * 2 ^ (N - deep)) (by decide) (by decide) (by simp [fixB]) hw64
      dim := fn 360 36 N (by decide) (by decide) (by simp [fixB]) (by omega)
      deep := fn 240 25 deep (by decide) (by decide) (by simp [fixB]) (by omega)
      num := fn 368 22 n (by decide) (by decide) (by simp [fixB]) hn64
      table := hN.agree fun r hr i hi => hkeep _ (hmN r hr i hi)
      tabs := fun t ht' i hi => by
        rw [hkeep _ (hmT t ht' i hi)]
        exact (ht t ht').1.1 i hi
      part := fun i hi => by
        have hi' : i < parts.length := hi
        have hP := hR.at_ i hi'
        have hm := hR.runs.mem _ (List.getElem_mem hi')
        have hle := hm.le
        have hmpos := hm.pos
        have hT := hshape.task i hi
        have hsrc := hT.src
        have hps := deepJob_part (m0 := m0) (N := N) (deep := deep) (n := n) (ps := ps) (xs := xs) (w := w)
          (ev := ev) (tb := tb) (out := g 40) (pl := g 24) (pt := g 41) hi'
        have hlen : ((deepJob m0 N deep n ps xs w ev tb (g 40) (g 24) (g 41) parts).part i).live.length =
            parts[i].2 := by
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
          exact hobj _ hr9 _ _ (by show _ ≤ 8 * ps.length; omega) (hW.pos _ hlt)
        · intro j hj
          have hj' : j < parts[i].2 := by rwa [hlen] at hj
          have hlow := hR.arm.low (parts[i].1 + j) (by omega)
          have hlv : ((deepJob m0 N deep n ps xs w ev tb (g 40) (g 24) (g 41) parts).part i).live[j] =
              ps.getD (parts[i].1 + j) 0 % 2 ^ (N - deep) := by
            simp [hps, deepPart]
          have hlp : ((deepJob m0 N deep n ps xs w ev tb (g 40) (g 24) (g 41) parts).part i).lp =
              off (g 24) (8 * parts[i].1) := by rw [hps]; rfl
          rw [hlv, hlp, hoo, ← Nat.mul_add]
          exact hlow
        · exact ksAt_window hks hsrc }

/-! ## The output's parts -/

/-- The bytes of a part of the output, and that they lie in it. -/
theorem deepJob_out (hn0 : 0 < n) (hr : RunsTo ps (N - deep) ps.length parts) {out pl pt : BitVec 64} {i : Nat}
    (hi : i < parts.length) :
    ((deepJob m0 N deep n ps xs w ev tb out pl pt parts).part i).dst = off out (8 * (n * parts[i].1)) ∧
    (deepJob m0 N deep n ps xs w ev tb out pl pt parts).outLen i = 8 * (n * parts[i].2) ∧
    8 * (n * parts[i].1) + 8 * (n * parts[i].2) ≤ 8 * (n * ps.length) ∧ 0 < 8 * (n * parts[i].2) := by
  have hm := hr.mem _ (List.getElem_mem hi)
  have hle := hm.le
  have hpos := hm.pos
  have h1 := Nat.mul_le_mul_left n hle
  have h2 := Nat.mul_pos hn0 hpos
  rw [Nat.mul_add] at h1
  refine ⟨by rw [deepJob_part hi]; rfl, ?_, by omega, by omega⟩
  show 8 * (_ * n) = _
  rw [deepJob_part hi]
  simp only [deepPart, List.length_map, List.length_range]
  rw [Nat.mul_comm n]

/-- **Each part of the output is in the output's block.** -/
theorem deepJob_out_in (hn0 : 0 < n) (hr : RunsTo ps (N - deep) ps.length parts) {out pl pt : BitVec 64}
    (hsz : 8 * (n * ps.length) < 2 ^ 64) {q : BitVec 64}
    (hq : ∃ i < parts.length, InRange ((deepJob m0 N deep n ps xs w ev tb out pl pt parts).part i).dst
      ((deepJob m0 N deep n ps xs w ev tb out pl pt parts).outLen i) q) : InRange out (8 * (n * ps.length)) q := by
  obtain ⟨i, hi, hq⟩ := hq
  obtain ⟨h1, h2, h3, -⟩ := deepJob_out hn0 hr hi (m0 := m0) (xs := xs) (w := w) (ev := ev) (tb := tb) (out := out)
    (pl := pl) (pt := pt)
  rw [h1, h2] at hq
  obtain ⟨j, hj, rfl⟩ := InRange.exists hq
  rw [off, addr_add]
  exact inRange_ofNat (by omega) (Nat.le_of_lt hsz)

end

end

end ProverAsm.Commit.X64.Rows
