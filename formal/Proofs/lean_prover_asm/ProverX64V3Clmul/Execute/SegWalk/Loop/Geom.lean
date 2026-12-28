module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.Inv

/-!
# `walk::<Segment>`'s loop: its regions are apart (x86-64)
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')

public section

variable [Kraken.Labels] {c : Ctx} {s : LS} {d : DataMem}

omit [Kraken.Labels] in
theorem Ctx.mem_regions_fixed {r : Region} (hr : r ∈ c.fixedRegs) : r ∈ s.regions c :=
  List.mem_append_left _ (List.mem_append_left _ hr)

omit [Kraken.Labels] in
theorem Ctx.mem_regions_seg {r : Region}
    (hr : r ∈ segRegions c.sa c.ga c.pgt c.n c.pg s.h c.gh s.mem.mem.g) : r ∈ s.regions c :=
  List.mem_append_left _ (List.mem_append_right _ hr)

omit [Kraken.Labels] in
theorem Ctx.mem_regions_block {r : Region} (hr : r ∈ s.blocks) : r ∈ s.regions c :=
  List.mem_append_right _ hr

/-- A fixed region is apart from the loop's blocks. -/
theorem Held.fixed_block (H : Held c s d) {r q : Region} (hr : r ∈ c.fixedRegs) (hq : q ∈ s.blocks) :
    Apart r.1 r.2 q.1 q.2 :=
  (List.pairwise_append.mp H.disj.2).2.2 r (List.mem_append_left _ hr) q hq

/-- The segment's machine's regions are apart from the loop's blocks. -/
theorem Held.seg_block (H : Held c s d) {r q : Region}
    (hr : r ∈ segRegions c.sa c.ga c.pgt c.n c.pg s.h c.gh s.mem.mem.g) (hq : q ∈ s.blocks) :
    Apart r.1 r.2 q.1 q.2 :=
  (List.pairwise_append.mp H.disj.2).2.2 r (List.mem_append_right _ hr) q hq

/-- A region of the loop does not wrap. -/
theorem Held.noWrap (H : Held c s d) {r : Region} (hr : r ∈ s.regions c) : NoWrap r.1 r.2 :=
  H.disj.1 r hr

/-- A byte of two apart regions is impossible. -/
theorem Held.not_both (H : Held c s d) {r q : Region} (hr : r ∈ s.regions c) (hq : q ∈ s.regions c)
    (hap : Apart r.1 r.2 q.1 q.2) {p : BitVec 64} (h1 : InRange r.1 r.2 p) (h2 : InRange q.1 q.2 p) :
    False :=
  not_inRange_of_apart' (H.noWrap hr) (H.noWrap hq) hap h1 h2

end

end ProverX64V3Clmul.Execute.SegWalk.Loop
