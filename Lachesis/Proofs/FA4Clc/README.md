# Causal FlashAttention-4

[`causal`, `causal_attention` and `host_attention`](Theorem.lean) give the launches, safety, realizability and numerical guarantees. The [contract](Contract.lean) describes the launch. The safety proof covers every assignment of cancelled clusters that the model permits.

## Safety under D-UB

[`defined_steps`](Progress.lean) uses [`ordinary`](Issued.lean) to reduce an undefined execution to a failure on ordinary runs. The [warp cut](../Kit/Warp/Cut.lean) retains ordinary prefixes that agree on the participants of each retained meeting. The execution graph still includes the later instructions.

The [mailbox monitor](Steer/Mailbox.lean) tracks both barrier words and the response bytes across that cut. Its [handshake](../Kit/Barriers/Dispatch/Handshake.lean) relates one send per turn to one acknowledgment by each lane. The [read proof](../Kit/Barriers/Dispatch/Delivery.lean) uses the send's completion before the read and the reader's own proxy fence and acknowledgment before reuse.

[`Monitor.replies`](../Kit/Barriers/Dispatch/Sender.lean) first excludes a failure before the first response. An interrupted sender with the fewest full waits would then have all the responses needed to justify its prefix. [`issued_agreement`](Issued.lean) shows that such a failure requires a deallocation, which the sender warp never reaches. Other warps can reach their final deallocation. The same [retry argument](../Kit/Warp/Retry.lean) used by [FA4](../FA4/README.md) rules out a later instruction there supplying an earlier run.
